module

public import J2.TwoQuintics.Angular
public import J2.ThreeNineteen.Twelve

/-! # Two separated residues force incompatible angular and position equations -/

@[expose] public section
noncomputable section
namespace J2.TwoQuintics
open Polynomial Residue Poles MomentOrder TwoTwentyEight

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H : Plane K} {f M : K[X]} {z J v : K}

open scoped Classical
variable {G : Plane K} {F : K[X]}

omit [CharZero K] [IsAlgClosed K] in
theorem weight (a : K) : MomentLead 4 7 1 (y K+MvPolynomial.C a*y K^2) := by
  obtain ⟨hy,he⟩ := MomentLead.y K 4 7
  have hh := (hy.pow 2).C_mul a
  have hv := hy.add (hh.mono (by decide))
  refine ⟨hv,?_⟩
  rw [initialCol,hv.border_reindex,map_add,hh.face_zero (by decide),add_zero]
  rw [initialCol,hy.border_reindex] at he
  exact he

theorem read (h : Twins P Q R f J) (hz : f.rootMultiplicity z = 5)
    (hf : f = (X-C z)^5*F) (hg : MomentLead 4 7 1 G)
    (hv : Value (center z P^2) (G*center z Q) 30 200 4 v) :
    ∃ x : K, angle x = 0 ∧ 7*(F.eval z)^3*v^7*x = -J := by
  have u := h.chart hz (by decide)
  obtain ⟨_,_,path,_,t⟩ := u.forced (by decide +kernel) (by decide : Nat.Coprime 4 7) rfl
  obtain ⟨rfl,rfl⟩ := path.trivial u (by decide)
  have hh := t.endForm u path h.first h.second (h.centered z) hf (d := 1) rfl (by decide) rfl
  obtain ⟨T,hT,ht,hd⟩ := hv.weighted_power_leading (by decide) t.ap t.bp t.first t.second
    hg rfl (by decide) hh.da
  exact angular (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using hh)
    h.jn hT ht (by simpa only [pow_one] using hd)

theorem Twins.exclude (h : Twins P Q R f J) : False := by
  obtain ⟨M,hm⟩ := pair_factor h.toFace h.root h.secondRoot (d := 2) rfl
  obtain ⟨z,hz,hpos⟩ := h.position_ratio hm
  obtain ⟨v,h₀,h₁⟩ := h.opposite
  have hv₀ := h₀.negate
  rw [map_pow,map_mul,← neg_mul] at hv₀
  rw [map_pow,map_mul] at h₁
  have hleft : -center 0 (vertical (span K)) = y K+MvPolynomial.C (-1:K)*y K^2 := by
    rw [span,map_mul,map_sub,vertical_X,map_one,center,map_mul,map_sub,map_one,subst_y,map_zero,
      map_neg,map_one]
    ring
  have hright : center 1 (vertical (span K)) = y K+MvPolynomial.C (1:K)*y K^2 := by
    rw [span,map_mul,map_sub,vertical_X,map_one,center,map_mul,map_sub,map_one,subst_y,map_one]
    ring
  rw [hleft] at hv₀
  rw [hright] at h₁
  have hl : f = (X-C 0)^5*((X-1)^5*M) := by rw [hm.factor,span,map_zero,sub_zero,mul_pow,mul_assoc]
  have hr : f = (X-C 1)^5*(X^5*M) := by rw [hm.factor,span,map_one,mul_pow,mul_comm (X^5),mul_assoc]
  obtain ⟨x,hx,he⟩ := read h h.root hl (weight _) hv₀
  obtain ⟨y,hy,hf⟩ := read h h.secondRoot hr (weight _) h₁
  norm_num at he hf
  have hn : v ≠ 0 := by intro hv; simp [hv,h.jn] at he
  apply incompatible hpos hx hy
  apply mul_left_cancel₀ (show 7*M.eval 0^3*v^7 ≠ 0 by simp [hm.left,hn])
  rw [hz] at hf
  linear_combination he-hf

theorem tenth (g : Routed P Q H z 3 7 33 12 33 12 3 1 3 2 5 ⟨33,3,[]⟩) : False := by
  obtain ⟨_,_,_,f,_,h⟩ := full_class g.toBranch (γ := 4) rfl rfl (l := 1)
    (by decide) (by decide) (by decide +kernel)
  by_cases hc : (group f 5).card ≤ 1
  · exact ThreeNineteen.quintic_single h hc
  obtain ⟨_,_,_,_,_,hh⟩ := normalize h (by omega)
  exact hh.exclude

end J2.TwoQuintics
