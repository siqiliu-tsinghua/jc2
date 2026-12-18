module

public import J2.High384.Budget
public import J2.Mother26.Seventeen

/-! # The first child of the 26-fold position and its three lowest moments -/

@[expose] public section
noncomputable section
namespace J2.High384
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q B R G T H U V : Plane K} {A f g : K[X]} {z w J a b t : K}
    {D M k i j m n q l d N : ℕ} {L : ℕ → K[X]}

namespace PairCase
open Mother26 Cover Cluster Opposite Minors

private theorem resolve (hh : Chart P Q 2 3 16 2 26) :
    ∃ H z, Split26 P Q H z := by
  obtain ⟨U,V,i,j,d,e,path,c,t,u,he|⟨hlt,H,g,hm⟩⟩ := hh.resolve
  · exact absurd (c.gridEnd t u he (grid_one _) (grid_one _)) (by decide +kernel)
  have hn : Parent U 2 16 16 := fun _ _ h _ => h
  obtain ⟨L,ho,hl⟩ := Cluster.split c hn (grid_one _) (grid_one _) t u hlt g hm
  rw [show live 2 3 16 2 16 0 1 26 = [⟨1,2,6,3,0,[11,1,1]⟩] by decide +kernel,
    List.mem_singleton,Choice.mk.injEq] at hl
  obtain ⟨rfl,rfl,rfl,rfl,h₀,hl⟩ := hl
  obtain ⟨rfl,rfl⟩ := Sixfold.same path t (by decide)
  obtain ⟨z,hz,hr⟩ := Cluster.realize (g.col_ne t.bp) ho (show 11 ∈ masses L by simp [hl])
  rw [h₀] at ho
  exact ⟨H,z,t,u,g,hz,hr,h₀,L,ho,hl⟩

private theorem quiet (h : Pair P Q f z J) (hi : i ≤ 5)
    (hv : AtIndex P (G*Q) 52 160 i w) : w = 0 := by
  obtain ⟨B,R,hr,rfl⟩ := hv
  by_contra hn
  obtain ⟨t,k,U,V,hk,_,hB,ht,hw,hb,he⟩ := hr.local_pole (by decide) (by omega : i < 160) hn
  rw [h.first,order_pow h.monic.ne_zero] at ht
  by_cases hc : t^2 = z^2
  · rw [h.roots _ hc] at ht
    clear hB
    subst k
    have ht := h.terminal hc
    have hg : Bound (inward ↑(1:ℕ) ↑(2:ℕ)) (center t G) 0 := by
      intro d _
      rw [wt_inward]
      omega
    have hq : Bound (inward ↑(1:ℕ) ↑(2:ℕ)) (center t (G*Q)) (-((↑(1:ℕ):ℤ)*↑(33:ℕ))) := by
      rw [map_mul]
      simpa only [zero_add] using hg.mul ht.second
    exact he (Value.early ⟨U,V,hw,hb,rfl⟩ (by decide) ht.ap ht.bp ht.first hq
      (by omega) (by decide))
  have := h.rest t hc
  have hk' : k = 2 := by omega
  have hm := hw.power_weight hk hb (by omega : i+2*(2*6) < 160) he
    ((h.source.multiple G).centered t) (by omega)
  rw [hk'] at hm
  omega

private theorem below (hh : Chart P Q 2 3 16 2 26) (hi : i ≤ 16) (hj : j ≤ 2)
    (hv : Value P (y K^j*Q) 52 160 i w) : w = 0 := by
  obtain ⟨H,z,s⟩ := resolve hh
  have t := s.tie
  have hq := t.second.ypow_mul j 1
  rw [pow_one] at hq
  by_cases he : 2*i+51 < j+78
  · exact hv.early (by decide) t.ap t.bp t.first hq (by omega) (by omega)
  have hn := hv.next (by decide) t.ap t.bp t.first hq
    (j := 2*i-27-j) (M := 160) (by omega) (by omega)
  have hx := t.second.focus_ypow_mul j 1
  rw [pow_one,pow_one] at hx
  change AtIndex (focus 1 2 52 P) (focus 1 2 (j+1*78) (y K^j*Q)) 52 160 _ _ at hn
  rw [hx] at hn
  obtain ⟨α,β,J,ha,hb,h⟩ := s.child hh
  have hw := hn.scale ha β
  rw [mul_left_comm] at hw
  exact (mul_eq_zero.mp (quiet h (by omega) hw)).resolve_left (div_ne_zero hb ha)

private theorem pulse (hh : Chart P Q 2 3 16 2 26) (hv : Value P (y K*Q) 52 160 17 0) :
    False := by
  obtain ⟨H,z,s⟩ := resolve hh
  have t := s.tie
  have h₃ := t.second.ypow_mul 1 1
  rw [pow_one,pow_one] at h₃
  have hn := hv.next (by decide) t.ap t.bp t.first h₃
    (j := 6) (M := 160) rfl (by decide)
  have he := t.second.focus_ypow_mul 1 1
  simp only [pow_one] at he
  change AtIndex (focus 1 2 52 P) (focus 1 2 79 (y K*Q)) 52 160 6 0 at hn
  rw [he] at hn
  obtain ⟨α,β,J,ha,_,hc⟩ := s.child hh
  apply hc.pulse ((t.first.focus_character t.bp (by decide) (by decide)).scale _)
    ((t.second.focus_character t.bp (by decide) (by decide)).scale _)
  rw [mul_left_comm]
  exact hn.scale_zero ha β

private theorem read (h : Face 2 3 16 2 32 P Q f J) (hr : f.rootMultiplicity 0 = 26)
    (ht : Minors.Table P Q B 64 160 1 L) (he : border B = border P)
    (hj : j ≤ 2) (hi : i ≤ 17) :
    Value P (y K^j*Q) 52 160 i ((L j).coeff i) := by
  obtain ⟨W,hW,hL⟩ := ht j hj
  rw [← hL,slice_coeff]
  have hx := hW.select_power (z := 0) (k := 52) (by
    rw [he,h.first,order_pow h.monic.ne_zero,hr]) (by decide) (by decide)
    (by omega : i+2*(2*16) < 160) (h.source.multiple _) (by
      intro t hn _
      have hm := two_orders h.monic.ne_zero hn
      rw [hr,h.degree] at hm
      rw [he,h.first,order_pow h.monic.ne_zero]
      have hs : (↑(2*16:ℕ)+i-↑(3*16:ℕ):ℤ) ≤ 1 := by omega
      exact ⟨by omega,lt_of_le_of_lt (mul_le_mul_of_nonneg_right hs
        (Int.natCast_nonneg _)) (by omega)⟩)
  simpa only [center,map_zero,add_zero,subst_id,AlgHom.id_apply] using hx

theorem visible (h : Face 2 3 16 2 32 P Q f J) (hr : f.rootMultiplicity 0 = 26)
    (ht : Minors.Table P Q B 64 160 1 L) (he : border B = border P)
    (hc : RationalMinors.Cap 64 160 3 16 160 1 L) :
    X^34 ∣ (principal L 2).det ∧ (principal L 2).det.coeff 34 ≠ 0 := by
  have hh := h.at_zero hr (by decide)
  have hz (j : ℕ) (hj : j ≤ 2) : X^17 ∣ L j :=
    X_pow_dvd_iff.mpr fun i hi => below hh (by omega : i ≤ 16) hj (read h hr ht he hj (by omega))
  have hv : (L 1).coeff 17 ≠ 0 := by
    intro hu
    have hx := read h hr ht he (by decide : 1 ≤ 2) (le_refl 17)
    rw [hu,pow_one] at hx
    exact pulse hh hx
  have h₀ : (L 0).coeff 17 = 0 := by
    have hm : (principal L 1).det = L 0 := by
      rw [Matrix.det_fin_one]
      rfl
    rw [← hm]
    exact hc (n := 2) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by rw [hm]; exact hz _ (by decide))
  have h₁ : X^18 ∣ L 0 := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    by_cases hu : i = 17
    · rwa [hu]
    exact X_pow_dvd_iff.mp (hz _ (by decide)) _ (by omega)
  obtain ⟨A,hA⟩ := h₁
  obtain ⟨D,hD⟩ := hz 1 (by decide)
  obtain ⟨F,hF⟩ := hz 2 le_rfl
  rw [hD,coeff_X_pow_mul',ite_eq_left le_rfl,tsub_self,coeff_zero_eq_eval_zero] at hv
  rw [ExtraTwentyThree.second_det,hA,hD,hF,show X^18*A*(X^17*F)-X^17*D*(X^17*D) =
    X^34*(X*A*F-D^2) by ring]
  refine ⟨dvd_mul_right _ _,?_⟩
  rw [coeff_X_pow_mul',ite_eq_left le_rfl,tsub_self,coeff_zero_eq_eval_zero]
  simp [hv]

end PairCase

theorem track21 (g : Routed P Q H z 2 3 96 32 80 32 3 1 16 2 26 ⟨80,8,[]⟩) : False := by
  apply blocked g (.inr ⟨rfl,rfl⟩) (N := 160) (i := 34) (by decide)
  intro U V B J L h t he hc
  apply PairCase.visible (h.translate (z^3)) _ t he hc
  rw [order_comp h.monic.ne_zero (by rw [map_add,derivative_C]; simp),eval_add,eval_X,eval_C,
    zero_add,GD.unit_order g.col_ne,g.col_order]

end J2.High384
