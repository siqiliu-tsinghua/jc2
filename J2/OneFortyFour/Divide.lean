module

public import J2.OneFortyFour.Integral
public import J2.Cluster.Tree
public import J2.TwoRoots.Column

/-! # The three integral splits and the remaining split at five fourths -/

@[expose] public section
noncomputable section
namespace J2.OneFortyFour
open Residue Polynomial Opposite

variable {K : Type*} [Field K] {P Q U V H R S : Plane K} {J z α β : K}
  {f : Polynomial K}

theorem factor_eight (hf : f ≠ 0) (hd : f.natDegree = 9) (hz : f.rootMultiplicity z = 8) :
    ∃ c a : K, c ≠ 0 ∧ a ≠ 0 ∧ f.comp (X+C z) = C c*(X^8*(X-C a)) := by
  let g := f.comp (X+C z)
  have hg : g ≠ 0 := mt (comp_X_add_C_eq_zero_iff (t := z)).mp hf
  have hm := GD.unit_monic hg
  have ho : (GD.unitLeading g).rootMultiplicity 0 = 8 := by
    rw [GD.unit_order hg,show g = f.comp (X+C z) from rfl,order_comp hf (by simp),eval_add,eval_X,eval_C,zero_add,hz]
  obtain ⟨L,he,hn⟩ := order_factor hm.ne_zero 0
  rw [ho,map_zero,sub_zero] at he
  have hL := (monic_X_pow 8).of_mul_monic_left (show (X^8*L).Monic from he ▸ hm)
  have hd' : (GD.unitLeading g).natDegree = 9 := by
    rw [GD.unit_degree hg,show g = f.comp (X+C z) from rfl,natDegree_comp,natDegree_X_add_C,mul_one,hd]
  rw [he,natDegree_mul (pow_ne_zero _ X_ne_zero) hL.ne_zero,natDegree_X_pow] at hd'
  rw [← coeff_zero_eq_eval_zero] at hn
  have hc := leadingCoeff_ne_zero.mpr hg
  refine ⟨_,_,hc,neg_ne_zero.mpr hn,?_⟩
  rw [map_neg,sub_neg_eq_add,← hL.eq_X_add_C (by omega),← he,GD.unitLeading,
    mul_left_comm,← map_mul,mul_inv_cancel₀ hc,map_one,mul_one]

namespace Stage

theorem parent (g : Chart P Q 2 3 12 3 9) : Cluster.Parent P 2 12 3 := by
  intro d e hd h
  have h₁ := h 0
  rw [row_order_zero,g.first.ord] at h₁
  have hh := cancel_step (n := 9) (by decide : 0 < 2) h₁
  simpa only [← Nat.mul_sub] using Nat.dvd_sub hd hh

theorem path (g : Stage P Q R J) (s : Shifts 2 3 3 9 P Q U V) : ∃ S, Stage U V S J := by
  induction s with
  | refl => exact ⟨R,g⟩
  | push _ t ht _ _ ih =>
    obtain ⟨_,g'⟩ := ih
    exact ⟨_,g'.shift _ t.ap (by omega)⟩

theorem group_of_eight
    (hp : Bound (inward 1 1) P (-18)) (hq : Bound (inward 1 1) Q (-27))
    (hf : f ≠ 0) (hd : f.natDegree = 9) (hz : f.rootMultiplicity z = 8)
    (ha : α ≠ 0) (hb : β ≠ 0)
    (hu : border (child 18 P) = C α*f^2) (hv : border (child 27 Q) = C β*f^3) :
    ∃ a α β, Group (subst (x K) (shiftY 1 z) P) (subst (x K) (shiftY 1 z) Q) a α β := by
  obtain ⟨c,a,hc,hn,he⟩ := factor_eight hf hd hz
  refine ⟨a,α*c^2,β*c^3,?_⟩
  exact ⟨hn,mul_ne_zero ha (pow_ne_zero 2 hc),mul_ne_zero hb (pow_ne_zero 3 hc),
    hp.subst (bound_x _ _) (bound_shiftY (by decide) _),
    hq.subst (bound_x _ _) (bound_shiftY (by decide) _),
    by rw [child,reindex_shear (by decide),border_center,← child,hu,
      mul_comp,C_comp,pow_comp,he,mul_pow,map_mul,map_pow,mul_assoc],
    by rw [child,reindex_shear (by decide),border_center,← child,hv,
      mul_comp,C_comp,pow_comp,he,mul_pow,map_mul,map_pow,mul_assoc]⟩

theorem group_of_split (t : Tie P Q 2 3 9 1 1)
    (s : Split P Q H 2 3 9 1 1) (hz : (col H).rootMultiplicity z = 8) :
    ∃ t a α β, Group (subst (x K) (shiftY 1 t) P) (subst (x K) (shiftY 1 t) Q) a α β := by
  refine ⟨z,?_⟩
  obtain ⟨a,b,ha,hb,hp,hq⟩ := s.powers
  apply group_of_eight t.first t.second (s.col_ne (by decide)) (s.degree (by decide)) hz ha hb
  · have ht : Bound (inward 1 1) P (-↑(18:ℕ)) := t.first
    rw [child,ht.border_reindex]
    change col (front P (2*9) 1 1) = _
    rw [hp,map_mul,col_C,map_pow]
  · have ht : Bound (inward 1 1) Q (-↑(27:ℕ)) := t.second
    rw [child,ht.border_reindex]
    change col (front Q (3*9) 1 1) = _
    rw [hq,map_mul,col_C,map_pow]

theorem nine_choices : Cluster.live 2 3 12 3 3 0 1 9 =
    [⟨1,1,3,2,8,[1]⟩,⟨1,1,3,2,1,[8]⟩,⟨1,1,3,2,0,[8,1]⟩,⟨5,4,3,7,5,[1]⟩] :=
  by decide +kernel

variable [CharZero K] [IsAlgClosed K]

theorem at_eight (g : Stage P Q R J)
    (hp : Bound (inward 1 1) P (-18)) (hq : Bound (inward 1 1) Q (-27))
    (hf : f ≠ 0) (hd : f.natDegree = 9) (hz : f.rootMultiplicity z = 8)
    (ha : α ≠ 0) (hb : β ≠ 0)
    (hu : border (child 18 P) = C α*f^2) (hv : border (child 27 Q) = C β*f^3) :
    False := by
  obtain ⟨a,α',β',hg⟩ := group_of_eight hp hq hf hd hz ha hb hu hv
  exact hg.impossible (g.shift z (by decide : 0 < 1) (by decide))

theorem resolve_nine (g : Chart P Q 2 3 12 3 9) :
    ∃ U V, Shifts 2 3 3 9 P Q U V ∧
      ((∃ t a α β, Group (subst (x K) (shiftY 1 t) U) (subst (x K) (shiftY 1 t) V) a α β) ∨
       ∃ H, Tie U V 2 3 9 5 4 ∧ Split U V H 2 3 9 5 4 ∧ (col H).rootMultiplicity 0 = 5) := by
  obtain ⟨U,V,a,b,d,e,path,h,t,u,he|⟨hlt,H,s,hm⟩⟩ := g.resolve
  · exact absurd (h.gridEnd t u he (grid_one _) (grid_one _)) (by decide +kernel)
  refine ⟨U,V,path,?_⟩
  obtain ⟨L,ho,hL⟩ := Cluster.split h (parent h) (grid_one _) (grid_one _) t u hlt s hm
  rw [nine_choices] at hL
  simp only [List.mem_cons,Cluster.Choice.mk.injEq,List.not_mem_nil,or_false] at hL
  rcases hL with ⟨rfl,rfl,_,_,h₀,_⟩|⟨rfl,rfl,_,_,_,h₈⟩|⟨rfl,rfl,_,_,_,h₈⟩|⟨rfl,rfl,_,_,h₅,_⟩
  · exact .inl (group_of_split t s h₀)
  · obtain ⟨x,_,hx⟩ := Cluster.realize (s.col_ne t.bp) ho (show 8 ∈ masses L by simp [h₈])
    exact .inl (group_of_split t s hx)
  · obtain ⟨x,_,hx⟩ := Cluster.realize (s.col_ne t.bp) ho (show 8 ∈ masses L by simp [h₈])
    exact .inl (group_of_split t s hx)
  · exact .inr ⟨H,t,s,h₅⟩

theorem divide (g : Stage P Q R J) :
    ∃ U V S H, Shifts 2 3 3 9 P Q U V ∧ Stage U V S J ∧
      Tie U V 2 3 9 5 4 ∧ Split U V H 2 3 9 5 4 ∧ (col H).rootMultiplicity 0 = 5 := by
  obtain ⟨U,V,path,ho⟩ := resolve_nine g.chart
  obtain ⟨S,g'⟩ := g.path path
  rcases ho with ⟨t,a,α,β,hg⟩|⟨H,t,s,h₅⟩
  · exact (hg.impossible (g'.shift t (by decide : 0 < 1) (by decide))).elim
  · exact ⟨U,V,S,H,path,g',t,s,h₅⟩

end Stage
end J2.OneFortyFour
