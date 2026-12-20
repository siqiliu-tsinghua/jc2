module

public import J2.Five399.Position
public import J2.GD.Jet.FreeOrbit
public import J2.GD.Jet.Theta

/-! # The four coefficients left after removing all distinct roots -/

@[expose] public section
noncomputable section
namespace J2.Five399
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q H R U V G S T : Plane K} {f g l A B W p q D L F : K[X]}
    {u v z J a b d c : K} {i j k N m n : ℕ}

open Poles Cluster GD
open scoped Classical

variable {w t e x₁ x₂ r s : K}

variable [CharZero K] [IsAlgClosed K]

theorem orbit_jet (h : Clock 3 7 f W 1) (ho : Orbits f l 4 1)
    (hm : l.Monic) (hd : l.natDegree = 12) :
    ∃ T : K[X], T.eval 0 = 1 ∧ T.natDegree ≤ 5-(rad l).natDegree ∧
      Jet 3 7 5 l.reverse ((rad l).reverse*T) := by
  obtain ⟨κ,hκ⟩ := orbit_part_exists ho (by decide) (by omega) h.den
    (k := 5) (m := 3) (by rw [ho.total,hd])
  obtain ⟨t,_,T,ht⟩ := (hκ.divides ho (by decide) (by omega) (by decide)
    h.pos h.source).mp ⟨W,h⟩
  have hr := rad_monic l
  obtain ⟨h₁,h₂⟩ := hκ.data ho.pp
  have h₃ := h₁.sub_of_left (degree_lt_degree (show (C t).natDegree < κ.natDegree by
    rw [natDegree_C,h₂]; decide))
  have h₄ : (κ-C t).natDegree = 5 := by rw [natDegree_sub_C,h₂]
  have hv := (reverse_constant h₂ h₄).mpr
    (show κ-C (κ.eval 0-(κ-C t).eval 0) = κ-C t by rw [eval_sub,eval_C,sub_sub_cancel])
  rw [ht] at h₃ h₄ hv
  have hm' := hr.of_mul_monic_left h₃
  rw [hr.natDegree_mul hm'] at h₄
  rw [reverse_mul_of_domain] at hv
  exact ⟨T.reverse,reverse_origin hm',(reverse_natDegree_le _).trans (by omega),
    ((hκ.jet ho hm).lower (Nat.le_succ 5)).compare
      (by rw [eval_mul,reverse_origin hr,reverse_origin hm',one_mul]) |>.mpr
        (dvd_sub_comm.mp hv)⟩

omit [CharZero K] in
theorem quadratic (hm : L.Monic) (hd : L.natDegree = 2) : ∃ c d, L = pair c d := by
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_root L (degree_ne_of_natDegree_ne (by rw [hd]; decide))
  obtain ⟨T,ht⟩ := dvd_iff_isRoot.mpr hc
  have hm' := (monic_X_sub_C c).of_mul_monic_left (show ((X-C c)*T).Monic by rwa [← ht])
  rw [ht,(monic_X_sub_C c).natDegree_mul hm',natDegree_X_sub_C] at hd
  exact ⟨c,-T.coeff 0,by rw [ht,pair,map_neg,sub_neg_eq_add,← hm'.eq_X_add_C (by omega)]⟩

omit [CharZero K] [IsAlgClosed K] in
theorem radical (hn : l ≠ 0) (he : l = pair a b^5*pair c d)
    (ha : (pair c d).eval a ≠ 0) (hb : (pair c d).eval b ≠ 0) (hne : b ≠ a) :
    rad l = pair a b*(if c = d then X-C c else pair c d) := by
  simp only [pair,eval_mul,eval_sub,eval_X,eval_C,mul_ne_zero_iff,sub_ne_zero] at ha hb
  have hs : l.roots.toFinset = {a,b,c,d} := by
    ext z
    rw [Multiset.mem_toFinset,mem_roots hn,he]
    simp [pair,IsRoot,sub_eq_zero,or_assoc]
  rw [rad,hs,Finset.prod_insert (by simp [hne.symm,ha]),Finset.prod_insert (by simp [hb])]
  by_cases h : c = d
  · simp [h,pair,mul_assoc]
  rw [ite_eq_right h,Finset.prod_insert (by simp [h]),Finset.prod_singleton,pair,pair,mul_assoc]

end J2.Five399
