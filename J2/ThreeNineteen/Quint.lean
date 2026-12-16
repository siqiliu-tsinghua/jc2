module

public import J2.ThreeNineteen.Direct
public import J2.PowerTrace.Quintic
public import J2.PowerTrace.AtFace
public import J2.PowerTrace.Horizontal
public import J2.Cover.Orbit

/-! # The fourth trace at the two horizontal points of multiplicity 35 -/

@[expose] public section
noncomputable section
namespace J2.ThreeNineteen
open Polynomial Residue Sieve

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H T : Plane K} {z : K}
variable {A : K[X]} {R : Plane K}

theorem quint_pole {d : ℕ} (h : Branch P Q H z d 2 3 35 21 7 4 7 3 5)
    (hp : Top (axis 1) P 42) (hr : Fraction P (Q^3) 42 A R) (hd : A*slice P 42 ≠ 0) :
    slice R 41 ≠ 0 ∧ (A*slice P 42).rootMultiplicity 0 ≤ (slice R 41).rootMultiplicity 0+2 := by
  obtain ⟨U,V,T,S,J,g,hw,hT,hU,hV,hx⟩ := h.power_piece hp (by decide) (e := 56)
    rfl (N := 256) (by decide) hr
  obtain ⟨a,ha,h₁,h₂⟩ := Cover.orbit h
  obtain ⟨h₀,h₀'⟩ := Cover.positive_zero h
  have ht := h₁ a rfl
  have hl (w : K) (hn : w^4 ≠ a^4) : (GD.unitLeading (col H)).rootMultiplicity w ≤ 2 := by
    by_cases hz : w = 0
    · subst w; omega
    have := h₂ w hz hn
    omega
  have h₃ : X^48 ∣ slice S 41 := by
    refine X_pow_dvd_iff.mpr fun i hi => ?_
    rw [slice_coeff]
    by_contra hn
    obtain ⟨w,k,B,Y,hk,_,hz,hy,hb,he⟩ := hw.pole (by decide) (by omega : i < 256) hn
    rw [g.first,order_pow g.monic.ne_zero] at hz
    by_cases ho : w^4 = a^4
    · have hm := h₁ _ ho
      rw [hm] at hz
      subst k
      obtain ⟨_,_,path,_,t⟩ := (g.chart hm (by decide)).forced
        (by decide +kernel) (by decide : Nat.Coprime 4 3) (by decide)
      rw [map_pow] at hy
      have hv : Value (center w U) (center w V^3) 10 256 i (entry Y i 9) := ⟨_,_,hy,hb,rfl⟩
      exact he ((hv.power_shifts (by decide) path).early (by decide) t.ap t.bp t.first
        (t.second.inward_power 3) (by omega) (by decide))
    have hw' := hl _ ho
    have hv := hy.power_weight hk hb (by omega : i+2*(2*7) < 256) he
      ((g.source.power 3).centered w) (by omega)
    have := mul_nonpos_of_nonpos_of_nonneg
      (by omega : (↑(2*7:ℕ):ℤ)+i-↑(3*7*3:ℕ) ≤ 0) (Int.natCast_nonneg k)
    omega
  have h₄ : (slice S 41).coeff 48 ≠ 0 := by
    rw [slice_coeff]
    intro he
    have hv : Vanishes (center a U) (center a (V^3)) 10 256 48 := by
      refine Cover.orbit_zero hw (hT.trans g.first) g.monic g.degree
        ((rootMultiplicity_pos g.monic.ne_zero).mp h₀) (by decide) hU (hV.pow 3) (by decide)
        (a := 3) (by decide) (by decide) (by decide) (by decide) ha ht h₁ ?_ he
      intro w hw hn
      have hw' := hl _ hn
      rintro v ⟨_,_,hy,hb,hv⟩
      by_contra hh
      have := hy.power_weight (by omega) hb (by decide : 48+2*(2*7) < 256)
        (hv.trans_ne hh) ((g.source.power 3).centered w) (by omega)
      norm_num at this
      omega
    rw [map_pow] at hv
    exact GD.Quint23.exclude (g.chart ht (by decide)) hv
  obtain ⟨hn,hg⟩ := hx.ramified_order (by decide) hd (by decide : 48 < 256) h₃ h₄
  exact ⟨hn,by norm_num at hg; omega⟩

theorem twelfth (g : Routed P Q H z 2 3 84 21 35 21 7 4 7 3 5 ⟨35,7,[]⟩) : False := by
  obtain ⟨T,h⟩ := g.centered.toNormal.horizontal_data
  have hp := h.minimal.horizontal h.left
  have hq := h.minimal.horizontal_right h.right
  obtain ⟨n,R,hr⟩ := fraction hp.bound (by decide) (hq.bound.pow 3)
  have ha := pow_ne_zero n h.top_orders.1
  have hd := mul_ne_zero ha h.top_orders.1
  have hn := (quint_pole g.toBranch hp hr hd).1
  obtain ⟨t,ht,he⟩ := h.large_power_pole hr (by decide) ha hn (by decide : 4*21 ≤ 84)
    (by decide : 35+84 < 35*4)
  obtain ⟨L,w,M,B,u,v,D,c,k,path,hg,hw,hm⟩ := h.screened ht (lo := 315) (hi := 319)
    (by decide) (by decide)
  have ho : (row T).rootMultiplicity 0 = 35 := h.order_zero g.centered
  have hl : path.endpoint ≤ 49 := by
    by_cases hx : t = 0
    · rw [hw,hx,ho]; decide
    have hh := Cover.two_orders h.ne hx
    rw [ho,h.degree] at hh
    omega
  have hs : (sites (afterNine 315 319) 2 3 84 21).all (fun t =>
      decide (t.2.endpoint ≤ 49 → t.1 = Edge.mk 35 21 7 4 7 3 5 ∧ t.2.endpoint = 35)) = true := by
    rw [to319]
    decide +kernel
  obtain ⟨h₁,h₂⟩ := of_decide_eq_true (List.all_eq_true.mp hs _ hm) hl
  change path.endpoint = 35 at h₂
  simp only [Edge.mk.injEq] at h₁
  rcases h₁ with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have h' := h.translate t
  have hr' := hr.translate t
  rw [map_pow] at hr'
  have hu := (quint_pole hg.toBranch (h'.minimal.horizontal h'.left) hr' (by
    rw [slice_translateX,← mul_comp]
    exact mt comp_X_add_C_eq_zero_iff.mp hd)).2
  rw [slice_translateX,slice_translateX,← mul_comp,order_comp hd (by simp),
    order_comp hn (by simp),eval_add,eval_X,eval_C,zero_add] at hu
  norm_num at he hu
  omega

end J2.ThreeNineteen
