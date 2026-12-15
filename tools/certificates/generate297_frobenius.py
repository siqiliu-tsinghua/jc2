"""Characteristic 97 certificates for the eight signed square roots.

Each row is written in ascending degree order.  For every product we store
the negative quotient as well as the remainder, so Lean only has to verify
polynomial identities.  The inverse matrix sends the eight Frobenius rows
back to powers 0 through 7.
"""
from pathlib import Path

from flint import nmod_mat, nmod_poly

p = 97
X = nmod_poly([0, 1], p)
M = nmod_poly([62, 63, 17, 42, 27, 2, 10, 89, 1], p)
out = Path(__file__).resolve().parents[2] / "J2" / "EightCycles"


def row(poly):
    return "[" + ",".join(str(int(x)) for x in poly) + "]"


def reduce(poly):
    q, r = divmod(poly, M)
    return r, -q


def power(a, n):
    if n == 1:
        return a, []
    s, tail = power(a, n//2)
    r, q = reduce(s*s*(a if n % 2 else 1))
    return r, [(s, q)] + tail


def steps(cs):
    return "[" + ",\n      ".join("(" + row(s) + "," + row(q) + ")" for s, q in cs) + "]"


def save(name, deps, title, body):
    imports = "\n".join("public import J2.EightCycles." + f for f in deps.split())
    (out / (name + ".lean")).write_text(f"""module

{imports}

/-! # {title} -/

@[expose] public section
noncomputable section
namespace J2.EightCycles
open Check.Packed Polynomial

variable {{K ι : Type*}} [Field K] [CharP K 97] {{t v : K}}
    {{s : Finset ι}} {{a b : ι → K}}

{body.strip()}

end J2.EightCycles
""")


D, dq = reduce(X**2*M.derivative()**3)
S, sc = power(D, 48)
U = S.xgcd(M)[1] % M
one, uq = reduce(S*U)
assert one == 1


def setup():
    code = f"""
def modulus : Word := word {row(M)}

def slope : Word := word [63,34,126,108,10,60,623,8]

def raw : Word := prod (prod indet indet) (prod (prod slope slope) slope)

def factorRow : Row := {row(U)}

omit [CharP K 97] in
theorem model_ok (ht : (model K).IsRoot t) : Encodes t modulus 0 := by
  have he := at_ok t {row(M)}
  suffices atPoint t {row(M)} = 0 from this ▸ he
  norm_num [model,IsRoot] at ht
  norm_num [atPoint]
  linear_combination ht

omit [CharP K 97] in
theorem raw_ok (t : K) : Encodes t raw (weight (model K) t) := by
  have hs : Encodes t slope ((derivative (model K)).eval t) := by
    have he := at_ok t [63,34,126,108,10,60,623,8]
    suffices atPoint t [63,34,126,108,10,60,623,8] = (derivative (model K)).eval t from
      this ▸ he
    norm_num [atPoint,model,derivative_mul,derivative_pow]
    ring
  simpa only [raw,weight,sq,pow_succ,pow_zero,one_mul] using
    ((variable_word t).mul (variable_word t)).mul ((hs.mul hs).mul hs)

theorem inverse_weight (ht : (model K).IsRoot t) :
    weight (model K) t^48 * atPoint t factorRow = 1 := by
  have hf := model_ok ht
  have hw := at_ok t {row(D)}
  have he := equal_ok (by decide : 0 < 97) hf (raw_ok t) hw
    (q := {row(dq)}) (by decide +kernel)
  rw [← he] at hw
  have hs := at_ok t {row(S)}
  rw [raised_ok (by decide : 0 < 97) hf hw hs (d := 48)
    (cs := {steps(sc)}) (by decide +kernel)] at hs
  exact equal_ok (by decide : 0 < 97) hf (hs.mul (at_ok t factorRow)) (word_one t)
    (q := {row(uq)}) (by decide +kernel)

theorem regular (t : K) (ht : (model K).IsRoot t) : weight (model K) t ≠ 0 := by
  intro hz
  have := inverse_weight ht
  simp [hz] at this

theorem next_value (ht : (model K).IsRoot t) (hv : v^2*weight (model K) t = 1) :
    v^97 = v*atPoint t factorRow := by
  have hh := congrArg (fun x : K => x^48) hv
  simp only [mul_pow,← pow_mul,one_pow] at hh
  have he : v^(2*48) = atPoint t factorRow := by
    apply mul_right_cancel₀ (pow_ne_zero 48 (regular t ht))
    rw [hh,mul_comm,inverse_weight ht]
  rw [show 97 = 2*48+1 by rfl,pow_succ,he,mul_comm]
"""
    save("Inverse", "Reduction Span", "The first Frobenius multiplier at a simple root", code)


setup()

def iterate():
    data = [X**0, U]
    body = ["""set_option maxHeartbeats 2400000 in
theorem moments (ht : ∀ i ∈ s, (model K).IsRoot (a i))
    (hw : ∀ i ∈ s, b i^2*weight (model K) (a i) = 1)
    (hs : ∑ i ∈ s, b i = 0) (k : ℕ) (hk : k < 8) :
    ∑ i ∈ s, b i*a i^k = 0 := by
  let _ : Fact (Nat.Prime 97) := ⟨by decide⟩
  have hf := fun i hi => model_ok (ht i hi)
  have hv := fun i hi => next_value (ht i hi) (hw i hi)
  have h0 : Silent s a b [1] := by simpa [Silent,atPoint] using hs
  have h1 : Silent s a b factorRow := by
    have hh := congrArg (_root_.frobenius K 97) hs
    rw [map_sum,map_zero] at hh
    refine Eq.trans (Finset.sum_congr rfl fun i hi => ?_) hh
    exact (hv i hi).symm"""]
    for i in range(2, 8):
        t, cs = power(data[-1], p)
        r, q = reduce(U*t)
        data.append(r)
        body.append(f"""  have h{i} : Silent s a b {row(r)} := h{i-1}.next hf hv
    (pow := {row(t)}) (cs := {steps(cs)}) (by decide +kernel)
    (q := {row(q)}) (by decide +kernel)""")
    body.append("  have all : ∀ r ∈ ([\n    " +
                ",\n    ".join(["[1]", "factorRow"] + [row(r) for r in data[2:]]) +
                """] : List Row), Silent s a b r := by
    intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  interval_cases k""")
    matrix = nmod_mat([[int(r[j]) for j in range(8)] for r in data], p)
    inverse = matrix.inv()
    for i in range(8):
        coeffs = row([inverse[i, j] for j in range(8)])
        body.append(f"""  · exact moment (by decide : 0 < 97) all (l := {coeffs}) (by decide +kernel)""")
    save("Frobenius", "Inverse", "Invert the eight rows of the Frobenius calculation",
         "\n".join(body))


iterate()
