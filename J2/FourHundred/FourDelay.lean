module

public import J2.Residue.ChildDelay
public import J2.Poles.Angle
public import J2.Cover.Orbit

/-! # The two possible splits of a fourth-order side pole -/

@[expose] public section
noncomputable section
namespace J2.FourHundred
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f : K[X]} {i j : ℕ}

theorem pair_delay (h : Chart P Q 3 4 4 5 2) (hv : Value P Q 6 80 1 v) : v = 0 := by
  obtain ⟨U,V,a,b,d,e,path,g,t,c,he|⟨hlt,H,s,hm⟩⟩ := h.resolve
  · exact absurd (g.gridEnd t c he (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨L,_,hL⟩ := Cluster.split g g.parent_index
    (grid_one _) (grid_one _) t c hlt s hm
  rw [show live 3 4 4 5 2 0 1 2 = [⟨1,2,6,9,0,[1]⟩] by decide +kernel,
    List.mem_singleton,Choice.mk.injEq] at hL
  obtain ⟨rfl,rfl,_⟩ := hL
  exact (hv.shifts (by decide) path).early (by decide) t.ap t.bp t.first t.second
    (by decide) (by decide)

theorem four_delay (h : Chart P Q 3 4 20 7 4) {q : ℕ} (hq : 192 ≤ q)
    (hv : Value P Q 12 q 23 v) : v = 0 := by
  obtain ⟨U,V,a,b,d,e,path,g,t,c,he|⟨hlt,H,s,hm⟩⟩ := h.resolve
  · exact absurd (g.gridEnd t c he (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨L,ho,hL⟩ := Cluster.split g g.parent_index
    (grid_one _) (grid_one _) t c hlt s hm
  have hcases : (live 3 4 20 7 4 0 1 4).all (fun w =>
      decide (w.a = 4 ∧ w.b = 1 ∧ w.d = 4 ∧ w.e = 3 ∧
        (w.zero = 3 ∨ 3 ∈ w.orders) ∨ w.a = 9 ∧ w.b = 2 ∧ w.d = 4 ∧ w.e = 5 ∧
        w.zero = 0 ∧ w.orders = [2])) = true := by decide +kernel
  have hn := s.col_ne t.bp
  have hw := hv.shifts (by decide) path
  rcases of_decide_eq_true (List.all_eq_true.mp hcases _ hL) with
    ⟨rfl,rfl,rfl,rfl,h₀⟩|⟨rfl,rfl,rfl,rfl,h₀,hl⟩
  · obtain ⟨z,hz⟩ : ∃ z : K, (col H).rootMultiplicity z = 3 := by
      rcases h₀ with h₀|h₀
      · exact ⟨0,h₀⟩
      obtain ⟨z,_,hz⟩ := Cluster.realize hn ho h₀
      exact ⟨z,hz⟩
    have hh := hw.next (j := 3) (M := 80) (by decide) t.ap t.bp t.first t.second rfl (by omega)
    apply g.after_split t c s (G := 1) (i := 3) (N := 80) (by rw [one_mul]; exact hh) (by decide)
    intro x m hpos hx
    by_cases he : x = z
    · subst x
      rw [hz] at hx
      subst m
      exact .inr ⟨by decide,5,4,by decide +kernel,by decide,rfl,by decide,by decide⟩
    have hh := Cover.two_orders hn he
    rw [hx,hz,s.degree t.bp] at hh
    obtain rfl : m = 1 := by omega
    exact .inl (by decide)
  · by_contra hne
    obtain ⟨x,w,m,hw',hp,hx,hv'⟩ := hw.descend hne g.rp g.kp t s
      (M := 80) (j := 1) rfl (by omega) (by decide)
    have hh := ho.order_of_singleton hn h₀ hl (z := x) (by omega)
    obtain rfl : m = 2 := hx.symm.trans hh
    exact hw' (pair_delay (g.child t c s x hx (by decide)) hv')

end J2.FourHundred
