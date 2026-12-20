module

public import J2.ThreeNinetyEight.FortyTwoRead
public import J2.MomentOrder.Chart
public import J2.Poles.Column
import J2.Poles.Forced

/-! # A single quadratic test for the forty-twofold root -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyEight
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f : K[X]} {i j : ℕ}

private theorem forty (h : Data 2 3 12 1 48 3 P Q R f J) (hz : f.rootMultiplicity z = 42)
    (h₀ : f.rootMultiplicity 0 = 6) (hn : z ≠ 0) : False := by
  obtain ⟨H,L,g⟩ := FortyTwoFold.first (h.chart hz (by decide))
  have hb : border P = C (1:K)*((X-C z)^84*(X-C 0)^12) := by
    rw [h.first,two_roots h.monic hn h.degree h₀ hz,map_one,one_mul,map_zero,sub_zero,
      mul_pow,← pow_mul,← pow_mul,mul_comm]
  have isolate {G : Plane K} {i : ℕ} {v : K} (hi : i ≤ 13)
      (hv : AtIndex P (G*Q) 96 128 i v) :
      Value (center z P) (center z (G*Q)) 84 128 i v := by
    exact hv.only (k := 84) (l := 12) (by decide) (by decide) (by omega)
      one_ne_zero hn hb (h.source.multiple G) (by decide) (by omega)
  have hp : Level (dir 1 3) P 96 := h.table.first
  have hq : Level (dir 1 3) Q 144 := h.table.second
  have hd : (border P).natDegree = 96 := by rw [h.first,natDegree_pow,h.degree]
  have hv : AtIndex P (vertical ((X-C z)^2)*Q^1) 96 128 13 0 := by
    refine MomentOrder.power_top h.source (by decide) hp hq hd (by decide) (by decide)
      (E' := 264) (F' := 396) rfl rfl (by decide) (d := 2)
      (by rw [natDegree_pow,natDegree_X_sub_C]) ((monic_X_sub_C z).pow 2) (by decide) ?_
    intro p hp j hj
    refine ⟨(X-C z)^p,(monic_X_sub_C z).pow p,by rw [natDegree_pow,natDegree_X_sub_C,mul_one],fun v hv => ?_⟩
    rw [pow_one] at hv
    have hw := isolate (by omega) hv
    have hc : center z (vertical (X-C z)) = y K := by
      rw [map_sub,vertical_X,vertical_C]; simp [center]
    rw [map_mul,map_pow,map_pow,hc] at hw
    exact g.early (by omega) hw (by omega)
  have hc : center z (vertical (X-C z)) = y K := by
    rw [map_sub,vertical_X,vertical_C]
    simp [center]
  apply g.exclude
  intro j hj
  have he : ∃ v, Value (center z P) (y K^j*center z Q) 84 128 13 v ∧ (j = 2 → v = 0) := by
    obtain ⟨w,hw,hw'⟩ : ∃ w, AtIndex P (vertical ((X-C z)^j)*Q^1) 96 128 13 w ∧
        (j = 2 → w = 0) := by
      by_cases he : j = 2
      · subst j; exact ⟨0,hv,fun _ => rfl⟩
      obtain ⟨B,T,hT,_⟩ := prepared (by rw [h.first]; exact h.monic.pow 2) hd (by decide)
        (by decide : 0 < 128) (vertical ((X-C z)^j)*Q^1)
      exact ⟨_,⟨_,_,hT,rfl⟩,fun hh => (he hh).elim⟩
    rw [pow_one] at hw
    have hx := isolate le_rfl hw
    rw [map_mul,map_pow,map_pow,hc] at hx
    exact ⟨w,hx,hw'⟩
  exact he

theorem track40 (g : Routed P Q H z 2 3 84 48 84 48 2 1 12 1 42 ⟨84,12,[]⟩) : False := by
  obtain ⟨U,V,W,F,J,h,hw,h₀,_⟩ := input_column g.toBranch (γ := 3) rfl rfl
  have hn := pow_ne_zero 2 g.root_ne
  have he := Cover.two_orders h.monic.ne_zero hn
  rw [h.degree,hw] at he
  have ht := g.col_zero
  exact forty h hw (by omega) hn

end J2.ThreeNinetyEight
