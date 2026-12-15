module

public import J2.Variation.Recursion

/-! # Transport the three variations to the original rows and change scale -/

@[expose] public section
noncomputable section
namespace J2.Variation
open Polynomial Residue Cluster

variable {K : Type*} [Field K] {P Q U V W R T : Plane K}
    {f g p q e h : K[X]} {a c d J z : K} {i j n m l k : ℕ}


open OuterFour

abbrev Values (K : Type*) := ℕ → ℕ → K

def above (v : Values K) (k i : ℕ) := if k = 0 then 0 else v (k-1) i

def baseDegree (k : ℕ) := 12-3*k

structure Chain (v : Values K) (r a b c d : K) : Prop where
  one (k : ℕ) (hk : k ≤ 3) :
    v k 1 = r*(13*baseDegree k-12)*v k 0
  two (k : ℕ) (hk : k ≤ 3) :
    2*v k 2 = r*(13*baseDegree k+3)*v k 1+a*(12*baseDegree k-18)*v k 0
      + b*(baseDegree k+3)*above v k 0
  three (k : ℕ) (hk : k ≤ 3) :
    3*v k 3 = r*(13*baseDegree k+18)*v k 2+a*(12*baseDegree k-3)*v k 1
      + b*(baseDegree k+4)*above v k 1+c*(11*baseDegree k-24)*v k 0
      + d*(11*baseDegree k+27)*above v k 0

def table (P : Plane K) : Values K := fun k i => (coeffX P k).coeff (baseDegree k+i)

theorem column (hp : Bound (inward ↑(1:ℕ) ↑(3:ℕ)) P (-((↑(1:ℕ):ℤ)*↑(12:ℕ))))
    (hk : k ≤ 4) (i : ℕ) : line (angle P 12) (baseDegree k) i = table P k i := by
  rw [line,table,angle,coeffX_coeff,coeffX_coeff]
  exact hp.focus_read (by decide) (by unfold baseDegree; omega)

theorem Data.chain [CharZero K] {D B : Plane K}
    (h : Data (angle P 12) D B)
    (hp : Bound (inward ↑(1:ℕ) ↑(3:ℕ)) P (-((↑(1:ℕ):ℤ)*↑(12:ℕ)))) :
    ∃ r a b c d, Chain (table P) r a b c d := by
  obtain ⟨r,a,b,c,d,hf⟩ := h.recursions
  have ht (k : ℕ) (hk : k ≤ 3) (i : ℕ) :
      line (angle P 12) (baseDegree k+3) i = above (table P) k i := by
    rw [above]
    split_ifs with hz
    · subst k
      have hm : (coeffX (angle P 12) i).natDegree ≤ 12+i :=
        h.low.coeffX_le (by decide) (by push_cast; omega)
      exact coeff_eq_zero_of_natDegree_lt (hm.trans_lt (by unfold baseDegree; omega))
    rw [show baseDegree k+3 = baseDegree (k-1) by unfold baseDegree; omega]
    exact column hp (by omega) _
  refine ⟨r,a,b,c,d,?_,?_,?_⟩
  · intro k hk
    simpa only [column hp (show k ≤ 4 by omega)] using hf.one (baseDegree k)
  · intro k hk
    simpa only [column hp (show k ≤ 4 by omega),ht k hk] using hf.two (baseDegree k)
  intro k hk
  simpa only [column hp (show k ≤ 4 by omega),ht k hk] using hf.three (baseDegree k)

def change (u l w : K) (v : Values K) : Values K := fun k i => u^3*l^k*w^i*v k i

theorem change_above (u l w : K) (v : Values K) (k i : ℕ) :
    l*above (change u l w v) k i = u^3*l^k*w^i*above v k i := by
  cases k <;> simp [above,change,pow_succ]
  ring

theorem Chain.rescale {v : Values K} {r b : K} (h : Chain v r a b c d) (u l w : K) :
    Chain (change u l w v) (w*r) (w^2*a) (l*w^2*b) (w^3*c) (l*w^3*d) := by
  constructor <;> intro k hk
  · simp only [change]
    linear_combination u^3*l^k*w*h.one k hk
  · have he := change_above u l w v k 0
    simp only [change] at *
    linear_combination u^3*l^k*w^2*h.two k hk - w^2*b*(baseDegree k+3)*he
  have he := change_above u l w v k 0
  have hf := change_above u l w v k 1
  simp only [change] at *
  linear_combination u^3*l^k*w^3*h.three k hk - w^2*b*(baseDegree k+4)*hf
    - w^3*d*(11*baseDegree k+27)*he

end J2.Variation
