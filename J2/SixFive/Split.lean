module

public import J2.TwinFives.Short
public import J2.TwinTriples.Split
public import J2.TwoFiftyTwo.DoubleCover.Integer
public import J2.Poles.NestedSplit
public import J2.Residue.Select

/-! # The integral opening of a sixfold point over the (90,18) crossing -/

@[expose] public section
noncomputable section
namespace J2.SixFive
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V T W G : Plane K} {J u v w p z a b l : K}
    {f g L : K[X]} {D c m n i j q k N : ℕ}


structure Step (P Q H : Plane K) (w : K) : Prop where
  base : Chart P Q 2 3 18 5 6
  tie : Tie P Q 2 3 6 1 1
  cut : Cut 2 3 18 5 6 1 1 12 4
  split : Split P Q H 2 3 6 1 1
  order : (col H).rootMultiplicity w = 5

theorem resolve (h : Chart P Q 2 3 18 5 6) (hn : Parent P 2 18 3) :
    ∃ H w, Step P Q H w := by
  obtain ⟨U,V,a,b,d,e,path,g,t,c,he|⟨hlt,H,s,hm⟩⟩ := h.resolve
  · exact absurd (g.gridEnd t c he (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨L,ho,hL⟩ := Cluster.split g (transfer hn path.border_eq.1)
    (grid_one _) (grid_one _) t c hlt s hm
  have ht : live 2 3 18 5 3 0 1 6 =
      [⟨1,1,12,4,5,[1]⟩,⟨1,1,12,4,1,[5]⟩,⟨1,1,12,4,0,[5,1]⟩] := by decide +kernel
  simp only [ht,List.mem_cons,List.not_mem_nil,or_false,Choice.mk.injEq] at hL
  have hh := s.col_ne t.bp
  rcases hL with ⟨rfl,rfl,rfl,rfl,h₀,_⟩ | ⟨rfl,rfl,rfl,rfl,_,hl⟩ |
    ⟨rfl,rfl,rfl,rfl,_,hl⟩
  · obtain ⟨rfl,rfl⟩ := Sixfold.same path t (by decide)
    exact ⟨H,0,g,t,c,s,h₀⟩
  all_goals
    obtain ⟨rfl,rfl⟩ := Sixfold.same path t (by decide)
    obtain ⟨w,_,hw⟩ := Cluster.realize hh ho (show 5 ∈ Opposite.masses L by simp [hl])
    exact ⟨H,w,g,t,c,s,hw⟩

theorem Step.delay (h : Step P Q H z) (hi : i < 14)
    (hv : AtIndex (focus 1 1 12 P) (G*focus 1 1 18 Q) 12 160 i v) : v = 0 := by
  apply h.base.after_split h.tie h.cut h.split hv (by omega)
  intro t m hm ho
  by_cases hz : t = z
  · subst t
    rw [h.order] at ho
    subst m
    exact .inr ⟨by decide,7,3,by decide +kernel,by decide,rfl,by omega,by decide⟩
  have hx := Cover.two_orders (h.split.col_ne h.tie.bp) hz
  rw [ho,h.order,h.split.degree h.tie.bp] at hx
  obtain rfl : m = 1 := by omega
  exact .inl ⟨by decide,by omega⟩

theorem Step.early (h : Step P Q H z) (hi : i ≤ 21) (hq : i ≤ q+20)
    (hv : Value P (y K^q*Q) 12 256 i v) : v = 0 := by
  by_contra hn
  rw [← pow_one Q] at hv
  have hx : x K^(i-20) ∣ zoom 1 1 (y K^q) := by
    rw [map_pow,show zoom 1 1 (y K) = x K^1*y K from subst_y _ _,pow_one,mul_pow]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  obtain ⟨j,W,hj,hw⟩ := hv.power_child hn (by decide) h.tie.ap h.tie.bp
    h.tie.second h.tie.first hx (M := 160) (by omega)
  rw [pow_one] at hw
  exact hn (h.delay (by omega : j < 14) hw)

theorem Step.signal (h : Step P Q H z) (hv : Value P Q 12 256 21 0) : False := by
  obtain ⟨B,R,hr,he⟩ := hv.next (by decide) h.tie.ap h.tie.bp h.tie.first h.tie.second
    (j := 14) (M := 160) rfl (by decide)
  obtain ⟨hm,hd,⟨α,ha,hp⟩,_⟩ := h.split.normalized h.tie
  have hb := hr.border_of_degree (by decide) (hm.pow 2) (by rw [natDegree_pow,hd]) ha hp
  have hn := h.split.col_ne h.tie.bp
  have ht := hr.select (show (border B).rootMultiplicity z = 10 by
    rw [hb,order_pow hm.ne_zero,GD.unit_order hn,h.order]) (by decide) (by decide)
    (i := 14) (by decide) (h.base.focus_source h.tie h.cut) (by
      intro w hw _
      have hx := Cover.two_orders hn hw
      rw [h.order,h.split.degree h.tie.bp] at hx
      rw [hb,order_pow hm.ne_zero,GD.unit_order hn]
      constructor <;> omega)
  rw [he] at ht
  exact TwoFiftyTwo.DoubleCover.five
    (h.base.child h.tie h.cut h.split z h.order (by decide)) ht

end J2.SixFive
