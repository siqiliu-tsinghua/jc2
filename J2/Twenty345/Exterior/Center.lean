module

public import J2.Twenty345.Reverse.Small
public import J2.Transfer.Swap
public import J2.GD.Flux.Transport

/-! # Separating the two constant centers on the reverse face -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Reverse
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

open Residue
variable {K : Type*} [Field K] {P Q : Plane K} {o : Bud K}
    {i j k n m : ℕ} {d s : K} {A B : K[X]}

namespace Exterior

theorem moved (hl : Level (dir 2 3) P 40) (s : K) :
    exterior (center s P) = subst (x K) (shiftY 3 s) (exterior P) := by
  have h : Bound (dir 2 3) P (40*(3:ℤ)) := hl
  have hy : reindex (dir 2 3) (dir 2 3 1) 1 (y K) = y K := by
    simpa using reindex_ypow K (dir 2 3) 1
  rw [exterior,center,h.reindex_subst (bound_x _ _) (bound_center (by decide) s)
    (reindex_x K _),map_add,hy,reindex_C]
  rfl

theorem straight (hl : Level (dir 2 3) P 40)
    (hb : o.b = 0) (he : o.e = 0) (hg : o.g = 0) :
    zoom 5 1 (center o.d (exterior (center o.s P))) = o.endAt (exterior P) := by
  rw [moved hl]
  simp only [zoom,center,Bud.endAt,Bud.row,shiftY,hb,he,hg,subst_subst,subst_x,
    subst_y,subst_C,map_add,map_mul,map_pow,map_zero,zero_mul,pow_one,add_zero]
  rw [add_assoc]

theorem bound (hl : Level (dir 2 3) P 40) (s : K) :
    Level (dir 2 3) (center s P) 40 :=
  hl.subst (bound_x _ _) (bound_center (by decide) _)

theorem slot (hl : Level (dir 2 3) P 40) (s : K) (h : 2*i+n+3*j = 120) :
    (coeffX (exterior (center s P)) n).coeff j =
      ((coeffX P i).comp (X+C s)).coeff j := by
  rw [← coeffX_center,coeffX_coeff,coeffX_coeff]
  have hc : Bound (dir 2 3) (center s P) (40*(3:ℤ)) := bound hl s
  exact hc.dir_entry (by decide) (by omega)

theorem degree (hl : Level (dir 2 3) P 40) (s : K) (hi : 120 ≤ i+3*j) :
    (coeffX (exterior (center s P)) i).natDegree ≤ j := by
  have hc : Bound (dir 2 3) (center s P) (40*(3:ℤ)) := bound hl s
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [coeffX_coeff]
  by_contra hn
  have := hc.dir_invert (by decide) _ (MvPolynomial.mem_support_iff.mpr hn)
  rw [wt_dir,idx_left,idx_right] at this
  omega

theorem root_factor (hp : x K^100 ∣ zoom 5 1 (center d Q)) (hi : i+5*k ≤ 100) :
    (X-C d)^k ∣ coeffX Q i := by
  have hd : X^k ∣ (coeffX Q i).comp (X+C d) := by
    rw [← coeffX_center]
    apply X_pow_dvd_iff.mpr
    intro j hj
    rw [coeffX_coeff]
    by_contra hn
    have := deep_of_zoom hp _ (MvPolynomial.mem_support_iff.mpr hn)
    rw [wt_inward,idx_left,idx_right] at this
    omega
  obtain ⟨B,hB⟩ := hd
  have he := congrArg (fun A : K[X] => A.comp (X-C d)) hB
  simp only [comp_assoc,add_comp,X_comp,C_comp,sub_add_cancel,comp_X,mul_comp,pow_comp] at he
  exact ⟨_,he⟩

theorem divisible [CharZero K] (hl : Level (dir 2 3) P 40) (ho : Pair (exterior P) o)
    (hb : o.b = 0) (he : o.e = 0) (hg : o.g = 0) (hi : i+5*k ≤ 100) :
    (X^2-C (o.d^2))^k ∣ coeffX (exterior (center o.s P)) i := by
  have h₁ := root_factor (((straight hl hb he hg).symm) ▸ ho.first) hi
  have h₂ := root_factor (((straight hl (o := o.other) hb
    (by simp [Bud.other,he]) (by simp [Bud.other,hg])).symm) ▸ ho.second) hi
  have hc : IsCoprime (X-C o.d) (X-C (-o.d)) := by
    apply coprime_linear
    rw [eval_sub,eval_X,eval_C,sub_neg_eq_add,← two_mul]
    exact mul_ne_zero (by norm_num) ho.nz
  rw [show X^2-C (o.d^2) = (X-C o.d)*(X-C (-o.d)) by rw [map_neg,map_pow];ring,mul_pow]
  exact hc.pow.mul_dvd h₁ h₂

end Exterior

end J2.Twenty345.Reverse
