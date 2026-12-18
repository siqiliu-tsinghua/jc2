module

public import J2.Triple364Axis.Pair

/-! # Relative angular invariants of the two orbits -/

@[expose] public section
noncomputable section
namespace J2.Triple364Axis
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] {P Q R H G U V : Plane K}
    {A B T f g F S : K[X]} {a b z u v w J : K} {m i j n k : ℕ}
variable {c t x y₁ x₁ x₂ x₃ A₀ B₀ D₀ : K} {L : K[X]}

def tone4 (a c : K) := a^3*(a-c)^5
def common (a b v J : K) := (3:K)^20*(a-b)^11*v^9/J^2
def angular (x : K) := ∃ p e d t : K, FivePairs.AngleData p e d t ∧ x = e^9/(d*t)^2

theorem Setup.tone [IsAlgClosed K] (h : Setup P Q f L J) (s : Sites f L a b c)
    (ha : z^3 = a) (hz : f.rootMultiplicity z = 4) (hv : reading P Q a b z v) :
    angular (common a b v J*tone4 a c) := by
  let D := X^2+C z*X+C z^2
  let F := X*(D*(X^3-C b))^4*(X^3-C c)
  let G := D*(X^3-C b)*X^2
  have hf : f = (X-C z)^4*F := by
    rw [s.shape,heavy,← ha,map_pow]; unfold F D; ring
  have hp : probe a b = (X-C z)*G := by
    rw [probe,heavy,← ha,map_pow]; unfold G D; ring
  have hg : G.eval z = 3*z^4*(a-b) := by
    simp only [G,D,eval_mul,eval_sub,eval_add,eval_C,eval_X,eval_pow,← ha]
    ring
  have ht : F.eval z = z*(3*z^2*(a-b))^4*(a-c) := by
    simp only [F,D,eval_mul,eval_sub,eval_add,eval_C,eval_X,eval_pow,← ha]
    ring
  have hn : z ≠ 0 := fun e => s.an (by rw [← ha,e]; simp)
  have hd := sub_ne_zero.mpr s.ab
  have he := h.read_four hz hf (g := G) (by rw [hg]; simp [hn,hd]) (v := v)
    (by rw [← hp]; exact hv)
  change angular _ at he
  rw [ht,hg] at he
  convert he using 1
  rw [ratio,common,tone4]
  have heq : a^3 = z^9 := by rw [← ha]; ring
  rw [heq]
  field_simp

theorem Setup.tones [IsAlgClosed K] (h : Setup P Q f L J) (s : Sites f L a b c) :
    ∃ l, angular (l*tone4 (a/c) 1) ∧ angular (l*tone4 (b/c) 1) := by
  obtain ⟨z,t,v,ha,hb,hz,ht,hv,hw⟩ := h.pair s
  have hh := h.tone s ha hz hv
  have hk := h.tone s.swap hb ht hw
  rw [show common b a (-v) J = common a b v J by unfold common; ring] at hk
  refine ⟨common a b v J*c^8,?_,?_⟩
  · convert hh using 1
    unfold tone4
    have := s.cn
    field_simp
  convert hk using 1
  unfold tone4
  have := s.cn
  field_simp

end J2.Triple364Axis
