module

public import J2.TwoFiftyTwo.DoubleCover.Orbit
public import J2.ThreeCycle.Split
public import J2.Poles.PowerSum
public import J2.Residue.Descend

/-! # The two residue sums on the double cover at the sixfold points -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo.DoubleCover
open Polynomial Residue Poles Cluster ThreeCycle

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K}
    {J p q z : K}

theorem six_law (h : Chart P Q 2 3 21 5 6) (hJ : J ≠ 0)
    (hj : localJac (↑(2*21:ℕ)) (↑(3*21:ℕ)) P Q = MvPolynomial.C J*x K^100)
    (hx : Value P Q 12 360 25 p) (hy : Value P (Q^3) 12 360 150 q) : Law J p q := by
  obtain ⟨U,V,a,b,d,e,path,g,t,c,he|⟨hlt,H,s,hm⟩⟩ := h.resolve
  · exact absurd (g.gridEnd t c he (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨L,ho,hL⟩ := Cluster.split g g.parent_index (grid_one _) (grid_one _) t c hlt s hm
  rw [show live 2 3 21 5 6 0 1 6 = [⟨10,3,3,5,0,[1,1]⟩] by decide +kernel,
    List.mem_singleton,Choice.mk.injEq] at hL
  obtain ⟨rfl,rfl,rfl,rfl,h₀,hl⟩ := hL
  rw [h₀] at ho
  exact split_law g t c s (ThreeCycle.separable (s.col_ne t.bp) h₀ ho hl) hJ (path.keep hj)
    rfl rfl (by decide) (hx.shifts (by decide) path) (hy.power_shifts (by decide) path)

theorem seventeenth (g : Routed P Q H z 2 3 63 21 63 21 7 2 21 5 6 ⟨63,21,[]⟩) :
    False := by
  obtain ⟨U,V,R,J,h,_,_⟩ := Cover.full g.toBranch (γ := 9) rfl rfl
  obtain ⟨h₀,w,hn,hw,hw',hl⟩ := orbit g.toBranch le_rfl
  have hs : ((0:K)::[w,-w]).Nodup := by simp [hn,Ne.symm hn,(neg_ne_self.mpr hn).symm]
  have he : ∀ t ∈ [w,-w], (GD.unitLeading (col H)).rootMultiplicity t = 6 := by
    simp [hw,hw']
  have hh : ∀ t ∉ [w,-w], (GD.unitLeading (col H)).rootMultiplicity t ≤ 3 := by
    simpa using hl
  obtain ⟨a,ha,hv⟩ := h.power_sum (G := 336) (H := 504) (p := 1) (i := 25)
    (j := 173) (N := 360) (by decide) (by omega) (by decide) hs he
    rfl rfl (by decide) rfl (by decide) (by decide)
    (by intro t ht _; have := hh t ht; constructor <;> omega)
  obtain ⟨b,hb,ht⟩ := h.power_sum (G := 336) (H := 504) (p := 3) (i := 150)
    (j := 1182) (N := 360) (by decide) (by omega) (by decide) hs he
    rfl rfl (by decide) rfl (by decide) (by decide)
    (by intro t ht _; have := hh t ht; constructor <;> omega)
  have hc (t : K) (hx : t ∈ [w,-w]) : Law J (a t) (b t) :=
    six_law (h.chart (he t hx) (by decide)) h.jn (h.centered t)
      (by simpa only [pow_one] using hv t hx) (ht t hx)
  exact (hc w (by simp)).incompatible (hc (-w) (by simp)) h.jn
    (by simpa using ha) (by simpa using hb)

end J2.TwoFiftyTwo.DoubleCover
