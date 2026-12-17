module

public import J2.DoubleNine.Parent
public import J2.Cover.Orbit
public import J2.Poles.NestedSplit

/-! # The ninefold point has a ramified representative -/

@[expose] public section
noncomputable section
namespace J2.DoubleNine
open Polynomial Residue Poles MomentOrder Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V R H : Plane K} {z J v : K} {f L : K[X]} {i j w : ℕ}
open scoped Classical

open Opposite

def Ramified (P Q : Plane K) :=
  ∃ (U V H : Plane K) (L : K[X]), Shifts 3 4 5 9 P Q U V ∧ Chart U V 3 4 21 5 9 ∧
    Tie U V 3 4 9 9 4 ∧ Cut 3 4 21 5 9 9 4 3 11 ∧ Split U V H 3 4 9 9 4 ∧
    Orbits (GD.unitLeading (col H)) L 4 1 ∧ masses L = [1,1]

theorem opening (h : Chart P Q 3 4 21 5 9) (hp : Parent P 3 21 21) :
    Integral P Q ∨ Ramified P Q := by
  obtain ⟨U,V,a,b,d,e,path,c,t,u,he|⟨hlt,H,s,hm⟩⟩ := h.resolve
  · exact absurd (c.gridEnd t u he (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨L,ho,hl⟩ := Cluster.split c (transfer hp path.border_eq.1)
    (grid_one _) (grid_one _) t u hlt s hm
  have hchoices : (live 3 4 21 5 21 0 1 9).all (fun p =>
    decide ((p.a = 1 ∧ p.b = 1 ∧ p.d = 12 ∧ p.e = 4 ∧ 7 ∈ p.zero::p.orders) ∨
      (p.a = 9 ∧ p.b = 4 ∧ p.d = 3 ∧ p.e = 11 ∧ p.zero = 1 ∧ p.orders = [1,1]))) =
        true := by decide +kernel
  have hx : a = 1 ∧ b = 1 ∧ d = 12 ∧ e = 4 ∧ 7 ∈ (col H).rootMultiplicity 0::masses L ∨
      a = 9 ∧ b = 4 ∧ d = 3 ∧ e = 11 ∧ (col H).rootMultiplicity 0 = 1 ∧ masses L = [1,1] :=
    of_decide_eq_true (List.all_eq_true.mp hchoices _ hl)
  rcases hx with ⟨rfl,rfl,rfl,rfl,h₇⟩ | ⟨rfl,rfl,rfl,rfl,h₀,h₁⟩
  · obtain ⟨rfl,rfl⟩ := Sixfold.same path t (by decide)
    obtain ⟨α,β,J,ha,hb,hf⟩ := c.split_coordinates t u s
    have hroot : ∃ w, (col H).rootMultiplicity w = 7 := by
      rcases List.mem_cons.mp h₇ with h₀|h₀
      · exact ⟨0,h₀.symm⟩
      obtain ⟨w,_,hw⟩ := Cluster.realize (s.col_ne t.bp) ho h₀
      exact ⟨_,hw⟩
    obtain ⟨w,hw⟩ := hroot
    exact .inl ⟨_,_,_,_,w,⟨by decide,by decide,by simpa using t.first,by simpa using t.second,
      α,β,ha,hb,rfl,rfl⟩,hf,(GD.unit_order (s.col_ne t.bp) w).trans hw⟩
  rw [h₀] at ho
  exact .inr ⟨U,V,H,L,path,c,t,u,s,ho,h₁⟩

theorem has_branch (h : Branch P Q H z 84 3 4 63 21 7 2 21 5 9)
    (g : Cover.Data 3 4 21 5 2 U V (GD.unitLeading (col H)) J) :
    ∃ a : K, a ≠ 0 ∧ (GD.unitLeading (col H)).rootMultiplicity a = 9 ∧
      Ramified (center a U) (center a V) := by
  obtain ⟨w,hw,ho,hl⟩ := Cover.orbit h
  have h₀ := (Cover.positive_zero h).2
  have ht (t : K) : (GD.unitLeading (col H)).rootMultiplicity t ≤ 4 ∨
      (GD.unitLeading (col H)).rootMultiplicity t = 9 := by
    by_cases he : t = 0
    · subst t; omega
    rcases eq_or_ne (t^2) (w^2) with hh|hh
    · exact .inr (ho t hh)
    have := hl t he hh
    omega
  by_contra! hn
  refine not_all g (ho w rfl) ht ?_
  intro a ha
  have ha' : a ≠ 0 := by rintro rfl; omega
  have hc := g.chart ha (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact (opening hc (fun _ _ hh _ => hh)).resolve_right (hn a ha' ha)

end J2.DoubleNine
