module

public import J2.Six350.Profile
public import J2.Poles.NestedSplit
public import J2.Residue.ScaleZero
public import J2.Residue.CarryPowers

/-! # The sextuple point splits into mirrored points

The numerator determines the first slope and the list of multiplicities.
An odd slope numerator makes both normalized polynomials invariant under reflection.
-/

@[expose] public section
noncomputable section
namespace J2.Six350
open Polynomial Poles Residue Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H R U V : Plane K}
    {f : K[X]} {J w t : K} {r a d e : ℕ}

theorem resolve_six {ms : List ℕ} (hr : r = 2 ∨ r = 3 ∨ r = 5)
    (hlive : live r 7 10 4 10 0 1 6 = [⟨a,2,d,e,0,ms⟩])
    (h : Data r 7 10 4 10 6 P Q R f J) (p : TwoHundred.Positions f w t) :
    ∃ U V H, Shifts r 7 4 6 (center w P) (center w Q) U V ∧ Chart U V r 7 10 4 6 ∧
      Tie U V r 7 6 a 2 ∧ Cut r 7 10 4 6 a 2 d e ∧ Split U V H r 7 6 a 2 ∧
      ∃ L, Orbits (GD.unitLeading (col H)) L 2 0 ∧ Opposite.masses L = ms := by
  obtain ⟨U,V,A,b,D,E,path,g,t,u,he|⟨hlt,H,s,hm⟩⟩ := (h.chart p.heavy (by decide)).resolve
  · exact absurd (g.gridEnd t u he (grid_one _) (grid_one _))
      (by rcases hr with rfl|rfl|rfl <;> decide +kernel)
  obtain ⟨L,ho,hL⟩ := Cluster.split g (n := 10) (fun _ _ hv _ => hv)
    (grid_one _) (grid_one _) t u hlt s hm
  rw [hlive,List.mem_singleton,Choice.mk.injEq] at hL
  obtain ⟨rfl,rfl,rfl,rfl,h₀,hl⟩ := hL
  rw [h₀] at ho
  exact ⟨_,_,_,path,g,t,u,s,L,ho,hl⟩

omit [IsAlgClosed K] in
theorem mirrored {p i j M : ℕ} (h : Chart U V r 7 10 4 6)
    (t : Tie U V r 7 6 a 2) (u : Cut r 7 10 4 6 a 2 d e) (s : Split U V H r 7 6 a 2)
    (hv : Value V (U^p) 42 500 i 0) (ha : Odd a)
    (hi : j+a*(r*6*p) = 2*i+a*41) (hn : a*42+(a*(r*6*p)+M) ≤ 2*500) :
    ∃ P Q J, Face r 7 d e 6 P Q (GD.unitLeading (col H)) J ∧ mirror P = P ∧
      mirror Q = Q ∧ AtIndex Q (P^p) 42 M j 0 := by
  obtain ⟨α,β,J,_,hb,hf⟩ := normalized_child h t u s
  have he := hv.next_power (j := j) (M := M) (by decide) t.ap t.bp
    t.first t.second hi hn
  let P := MvPolynomial.C α*focus a 2 (r*6) U
  let Q := MvPolynomial.C β*focus a 2 (7*6) V
  have ht : AtIndex Q (P^p) 42 M j 0 := by
    unfold P
    rw [mul_pow,← map_pow]
    exact he.scale_zero hb (α^p)
  have hp : mirror P = P := by
    have hm : mirror (focus a 2 (r*6) U) = focus a 2 (r*6) U :=
      mirror_even t.first ha (by decide) (Even.mul_left (by decide : Even 6) r)
    unfold P
    rw [map_mul,hm,mirror,subst_C]
  have hq : mirror Q = Q := by
    have hm : mirror (focus a 2 (7*6) V) = focus a 2 (7*6) V :=
      mirror_even t.second ha (by decide) (by decide)
    unfold Q
    rw [map_mul,hm,mirror,subst_C]
  exact ⟨P,Q,J,hf,hp,hq,ht⟩

end J2.Six350
