module

public import J2.SevenPairs.Input
public import J2.Cluster.Normalized
public import J2.Poles.Leading

/-! # The first focused Jacobian, its normalized column and the common clock -/

@[expose] public section
noncomputable section
namespace J2.SevenPairs
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V T W G : Plane K} {J u v w p q z a b : K}
    {f g L : K[X]} {D c m n i j l N : ℕ}

open Opposite GD

abbrev lower (P : Plane K) := focus 1 2 (3*14) P
abbrev upper (Q : Plane K) := focus 1 2 (4*14) Q
def stem (a : K) (g : K[X]) := C (a^2) * g

structure Stage (P Q : Plane K) (a : K) (g : K[X]) : Prop where
  sep : a ≠ 0
  tie : Tie P Q 3 4 14 1 2
  monic : g.Monic
  degree : g.natDegree = 14
  first : border (lower P) = stem a g^3
  second : border (upper Q) = stem a g^4
  equation : ∃ J : K, J ≠ 0 ∧ localJac (↑(3*2:ℕ)) (↑(4*2:ℕ)) (lower P) (upper Q) = MvPolynomial.C J*x K^((3+4)*2-5)
  clock : ∃ S, Clock 5 2 g S (-(↑(2:ℕ):K)/↑(3:ℕ))
  child : ∀ z : K, ∀ m : ℕ, g.rootMultiplicity z = m → 0 < m →
    Chart (center z (lower P)) (center z (upper Q)) 3 4 2 5 m

omit [CharZero K] [IsAlgClosed K] in
theorem front_pair (hm : g.Monic) (hd : g.natDegree = 14) {r : ℕ}
    (hp : Bound (inward ↑(1:ℕ) ↑(2:ℕ)) P (-((↑(1:ℕ):ℤ)*↑(r*14:ℕ))))
    (hs : border P = (X^14*(X-C a)^2)^r)
    (hu : ∃ c : K, c ≠ 0 ∧ border (focus 1 2 (r*14) P) = C c*g^r) :
    border (focus 1 2 (r*14) P) = stem a g^r := by
  obtain ⟨c,_,he⟩ := hu
  have hd' : (g^r).natDegree = r*14 := by rw [natDegree_pow,hd]
  have ht := hp.initial_top (by decide)
  change (border (focus 1 2 (r*14) P)).coeff (r*14) = _ at ht
  have hx := coeff_X_pow_mul (((X-C a)^2)^r) (r*14) 0
  rw [zero_add] at hx
  rw [he,coeff_C_mul,← hd',(hm.pow r).coeff_natDegree,hd',mul_one,hs,mul_pow,← pow_mul,
    mul_comm 14,hx,coeff_zero_eq_eval_zero,eval_pow,eval_pow,eval_sub,eval_X,eval_C,zero_sub,neg_sq] at ht
  rw [he,ht,stem,mul_pow,map_pow]

theorem Input.stage (h : Input P Q R f J a b) :
    ∃ g L j, Stage P Q a g ∧ Orbits g L 2 j ∧ Shape j (masses L) := by
  obtain ⟨H,L,j,t,u,s,ho,hl⟩ := h.split
  obtain ⟨hm,hd,hp,hq⟩ := s.normalized t
  have hc := h.at_zero h.root (by decide)
  obtain ⟨S,hs,_⟩ := hc.clock t u s
  refine ⟨unitLeading (col H),L,j,⟨h.sep,t,hm,hd,?_,?_,Cluster.source hc t u,⟨S,unit_clock hs⟩,?_⟩,ho,hl⟩
  · exact front_pair (r := 3) (P := P) (a := a) hm hd t.first (by rw [h.first,h.factor]) hp
  · exact front_pair (r := 4) (P := Q) (a := a) hm hd t.second (by rw [h.second,h.factor]) hq
  intro z m hz hm'
  rw [unit_order (s.col_ne t.bp)] at hz
  exact hc.child t u s z hz (by omega)

def Plain (g : K[X]) : Prop := ∃ L, Orbits g L 2 0 ∧ masses L = [1,1,1,1,1,1,1]

omit [CharZero K] [IsAlgClosed K] in
theorem Plain.nz (h : Plain g) : g.eval 0 ≠ 0 := by
  obtain ⟨_,ho,_⟩ := h
  rw [ho.split,pow_zero,one_mul,expand_eval,zero_pow (by decide)]
  exact ho.nz

omit [IsAlgClosed K] in
theorem Plain.simple (h : Plain g) (hz : 0 < g.rootMultiplicity z) : g.rootMultiplicity z = 1 := by
  have hn : z ≠ 0 := by
    intro he
    rw [he,rootMultiplicity_eq_zero h.nz] at hz
    omega
  obtain ⟨L,ho,hl⟩ := h
  rw [ho.order hn] at hz ⊢
  have hh := (masses_mem L).mpr ⟨_,(GD.root_mem ho.ne).mpr hz,rfl⟩
  simpa [hl] using hh

namespace Stage
variable (h : Stage P Q a g)
include h
omit [CharZero K] [IsAlgClosed K] in
theorem sn : stem a g ≠ 0 := mul_ne_zero (C_ne_zero.mpr (pow_ne_zero _ h.sep)) h.monic.ne_zero

omit [CharZero K] [IsAlgClosed K] in
theorem sd : (stem a g).natDegree = 14 := by
  rw [stem,natDegree_C_mul (pow_ne_zero _ h.sep),h.degree]

omit [CharZero K] [IsAlgClosed K] in
theorem ord (z : K) : (stem a g).rootMultiplicity z = g.rootMultiplicity z := by
  rw [stem,rootMultiplicity_mul h.sn,rootMultiplicity_C,zero_add]
end Stage

end J2.SevenPairs
