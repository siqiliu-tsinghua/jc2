module

public import J2.ThreeCycle.Collect
public import J2.ThreeCycle.Sum

/-! # The two local residues above the same threefold ramification -/

@[expose] public section
noncomputable section
namespace J2.ThreeCycle
open Polynomial Residue

open OneThirtyTwo (cluster)
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} {f : Polynomial K} {u v z α β J x y p q : K}

theorem single_value (h : Chart (center z P) (center z Q) 2 3 3 5 1)
    (hp : border P = C α*(cluster u*cluster v)^2)
    (hq : border Q = C β*(cluster u*cluster v)^3)
    (hj : localJac (↑(2*3:ℕ)) (↑(3*3:ℕ)) P Q = MvPolynomial.C (3*J)*J2.x K^10)
    (hz : (cluster u*cluster v).rootMultiplicity z = 1) (he : z^3 = u)
    (hx : Value (center z P) (center z Q) 2 120 5 x)
    (hw : Value (center z P) (center z (Q^3)) 2 120 20 p) :
    162*α^3*x^2*(u^2*(u-v)^3) = 3*J*β ∧ 3*p = -(3*J)*x^2 := by
  obtain ⟨h₁,h₂⟩ := at_root h hp hq hj hz hx hw
  have hd : (derivative (cluster u*cluster v)).eval z = 3*z^2*(u-v) := by
    simp [cluster,derivative_mul,derivative_pow,he]
  rw [hd,mul_pow,mul_pow,← pow_mul z,show z^(2*3) = u^2 by rw [← he,← pow_mul]] at h₁
  exact ⟨by linear_combination h₁,h₂⟩

theorem stage (hu : u ≠ 0) (hv : v ≠ 0) (hn : u ≠ v) (he : (u+v)^2 = 6*u*v)
    (hf : f = cluster u*cluster v) (hs : f.Separable)
    (hp : border P = C α*f^2) (hq : border Q = C β*f^3)
    (ha : α ≠ 0) (hb : β ≠ 0) (hJ : J ≠ 0)
    (hj : localJac (↑(2*3:ℕ)) (↑(3*3:ℕ)) P Q = MvPolynomial.C (3*J)*J2.x K^10)
    (hc : ∀ z, f.rootMultiplicity z = 1 → Chart (center z P) (center z Q) 2 3 3 5 1)
    (cp : Cover.Character 2 3 0 P) (cq : Cover.Character 2 3 0 Q)
    (h₁ : AtIndex P Q 12 120 5 p) (h₂ : AtIndex P (Q^3) 12 120 20 q) : Law J p q := by
  obtain ⟨l,a⟩ := cycle hu
  obtain ⟨m,b⟩ := cycle hv
  obtain ⟨z,hz⟩ := List.exists_mem_of_length_pos (show 0 < l.length by rw [a.length]; decide)
  obtain ⟨w,hw⟩ := List.exists_mem_of_length_pos (show 0 < m.length by rw [b.length]; decide)
  have hm (t : K) : (cluster t).Monic := monic_X_pow_sub_C _ (by decide)
  have hmonic : f.Monic := hf ▸ (hm u).mul (hm v)
  have hd : f.natDegree = 6 := by
    rw [hf,(hm u).natDegree_mul (hm v),cluster,cluster,natDegree_X_pow_sub_C,
      natDegree_X_pow_sub_C]
  have hr (t : K) (ht : t ∈ l++m) : f.rootMultiplicity t = 1 := by
    apply le_antisymm (rootMultiplicity_le_one_of_separable hs _)
    apply (rootMultiplicity_pos hmonic.ne_zero).mpr
    rw [IsRoot,hf,eval_mul]
    rcases List.mem_append.mp ht with hl|hl
    · simp [cluster,a.roots _ hl]
    simp [cluster,b.roots _ hl]
  obtain ⟨r,s,h₃,h₄,rfl⟩ := collect a b hn hp ha hmonic hd hr cp cq h₁
    (by decide) (by decide) (by decide) hz hw
  obtain ⟨r',s',h₅,h₆,rfl⟩ := collect a b hn hp ha hmonic hd hr cp (cq.pow 3) h₂
    (by decide) (by decide) (by decide) hz hw
  have hd₁ := hr z (List.mem_append_left _ hz)
  have hd₂ := hr w (List.mem_append_right _ hw)
  have h₇ := hc z hd₁
  have h₈ := hc w hd₂
  rw [hf] at hp hq hd₁ hd₂
  obtain ⟨hx,hy⟩ := single_value h₇ hp hq hj hd₁ (a.roots _ hz) h₃ h₅
  rw [mul_comm (cluster u)] at hp hq hd₂
  obtain ⟨hw',hz'⟩ := single_value h₈ hp hq hj hd₂ (b.roots _ hw) h₄ h₆
  exact law ha hb hJ hv hn he hx hw' hy hz'

end J2.ThreeCycle
