module

public import J2.Poles.NestedSplit
public import J2.Residue.ChildDelay
public import J2.Residue.WeightedChild
public import J2.RatioMoment.Translation

/-! # The tenfold point opens into five double points at slope 11/5 -/

@[expose] public section
noncomputable section
namespace J2.Ten375
open Polynomial Residue Poles
open scoped Classical

open Cluster MomentOrder
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H U V W G : Plane K} {z a b v J : K} {f L : K[X]} {i p w N : ℕ}

structure Opening (P Q H : Plane K) : Prop where
  base : Chart P Q 2 3 25 4 10
  tie : Tie P Q 2 3 10 11 5
  cut : Cut 2 3 25 4 10 11 5 15 9
  split : Split P Q H 2 3 10 11 5
  orbit : ∃ L, Orbits (GD.unitLeading (col H)) L 5 0 ∧ Opposite.masses L = [2]
  double : ∀ t : K, 0 < (col H).rootMultiplicity t → (col H).rootMultiplicity t = 2

theorem opening (h : Chart P Q 2 3 25 4 10) :
    ∃ U V H, Shifts 2 3 4 10 P Q U V ∧ Opening U V H := by
  obtain ⟨U,V,a,b,d,e,path,g,t,c,he|⟨hlt,H,s,hm⟩⟩ := h.resolve
  · exact absurd (g.gridEnd t c he (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨L,ho,hL⟩ := Cluster.split g (n := 25) (fun _ _ hv _ => hv)
    (grid_one _) (grid_one _) t c hlt s hm
  rw [show live 2 3 25 4 25 0 1 10 = [⟨11,5,15,9,0,[2]⟩] by decide +kernel,
    List.mem_singleton,Choice.mk.injEq] at hL
  obtain ⟨rfl,rfl,rfl,rfl,h₀,hl⟩ := hL
  exact ⟨_,_,_,path,g,t,c,s,⟨L,by rwa [h₀] at ho,hl⟩,
    fun _ => ho.order_of_singleton (s.col_ne t.bp) h₀ hl⟩

/-- A weight of order p costs 11p in the new index. Each double point
costs a further 22. The truncation at three suffices through index 33. -/
theorem Opening.delay (h : Opening P Q H) (hi : 5*i < 143 + 11*min p 3)
    (hv : Value P (y K^p*Q) 20 512 i v) : v = 0 := by
  by_contra hn
  have t := h.tie
  rw [← pow_one Q] at hv
  have hh : x K^(11*min p 3) ∣ zoom 11 5 (y K^p) := by
    rw [map_pow,show zoom 11 5 (y K) = x K^11*y K from subst_y _ _,mul_pow,← pow_mul]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  obtain ⟨j,W,hj,hw⟩ := hv.power_child hn (by decide) t.ap t.bp t.second t.first hh
    (M := 128) (by omega)
  rw [pow_one] at hw
  apply hn
  refine h.base.after_split t h.cut h.split hw (by omega) ?_
  intro z m hm he
  have : m = 2 := he.symm.trans (h.double _ (by omega))
  rw [this]
  exact Or.inr ⟨by decide,22,3,by decide +kernel,by decide,rfl,by omega,by decide⟩

omit [CharZero K] [IsAlgClosed K] in
theorem move {m k r s c : ℕ} (past : RatioMoment.Before P Q m N i)
    (hm : 0 < m) (path : Shifts r s c k P Q U V)
    (hv : Value P (G*Q) m N i v) : Value U (G*V) m N i v := by
  simpa only [pow_one] using RatioMoment.Before.move (p := 1) (G := G)
    (i := i) (N := N) (v := v) (by rwa [pow_one]) hm path (by rwa [pow_one])

end J2.Ten375
