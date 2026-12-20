module

public import J2.ThreeNinetyEight.FiveRoots
public import J2.ThreeEightyFour.Sixteenths
public import J2.CommonRow.Compatible
public import J2.Cluster.Normalized

/-! # The common index and the heavy positions on a column of degree twenty-two -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyEight.TwentyTwo
open Polynomial Residue Poles MomentOrder CommonRow Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f L A B : K[X]} {i j k m n l p q d e r : ℕ}

open Opposite
open scoped Classical

abbrev Column (P Q : Plane K) (f : K[X]) (J : K) (i : ℕ) :=
  Exterior 2 3 22 9 22 i 1 P Q f J

structure Size (f : K[X]) : Prop where
  origin : f.rootMultiplicity 0 = 2
  bound : ∀ w, f.rootMultiplicity w ≤ 6
  six : Fives.Few f 6 2

theorem reduce_choices (h : Branch P Q H z 132 2 3 110 22 11 2 22 9 k)
    (hz : (GD.unitLeading (col H)).rootMultiplicity w = k)
    (h₁ : candidates 2 2 3 22 9 [1,k] = []) :
    ∃ i ∈ candidates 2 2 3 22 9 [2,k],
    ∃ (U V : Plane K) (J : K),
      Exterior 2 3 22 9 22 i 1 U V (GD.unitLeading (col H)) J ∧
      Level (dir 1 1) U 44 ∧ Level (dir 1 1) V 66 ∧
      (GD.unitLeading (col H)).rootMultiplicity 0 = 2 := by
  obtain ⟨a,b,J,_,_,t⟩ := Cover.face_coordinates h
  obtain ⟨hp,hl⟩ := Cover.positive_zero h
  obtain ⟨j,hj⟩ := CommonRow.index t (z := 0) hp (by omega)
  have hh := hj.mem t (l := [(GD.unitLeading (col H)).rootMultiplicity 0,k])
    (by simp only [List.mem_cons,List.not_mem_nil,or_false];rintro _ (rfl|rfl)
        · exact ⟨0,rfl⟩
        · exact ⟨w,hz⟩) 2
  have ht : (GD.unitLeading (col H)).rootMultiplicity 0 = 2 := by
    by_contra hn
    rw [show (GD.unitLeading (col H)).rootMultiplicity 0 = 1 by omega,h₁] at hh
    contradiction
  rw [ht] at hh
  have he : Exterior 2 3 22 9 22 j 1 _ _ _ J :=
    ⟨t,hj,rfl,by decide,⟨0,hp,by omega⟩,by intro j _ hc _;omega⟩
  have hu := (Cover.level (u := 11) (v := 2) (B := 22) (D := 22) (γ := 13) rfl rfl
    h.degrees.left h.leading_left.bound).C_mul a
  obtain ⟨U,V,u,_,hp,hq⟩ := he.lower (fun _ _ => True) (by intros;trivial) trivial (by decide) hu
  exact ⟨j,hh,U,V,J,u,hp,hq,ht⟩

theorem size (h : Branch P Q H z 132 2 3 110 22 11 2 22 9 k)
    (hk : k = 4 ∨ k = 6) (h₀ : (GD.unitLeading (col H)).rootMultiplicity 0 = 2) :
    Size (GD.unitLeading (col H)) := by
  obtain ⟨x,xn,hx,_⟩ := Cover.orbit h
  obtain ⟨L,_,ho,_⟩ := h.positions
  have hh := h.column_positions ho
  rw [hh.order_zero] at h₀
  refine ⟨hh.order_zero.trans h₀,?_,Fives.few hh (by omega) (n := 1) (by omega)⟩
  intro t
  by_cases ht : t = 0
  · rw [ht,hh.order_zero]; omega
  by_cases he : t^2 = x^2
  · rw [hx t he]; omega
  have hd := hh.total
  rw [GD.unit_degree h.col_ne,h.col_degree,h₀] at hd
  have hv := Cover.two_orders hh.ne he
  rw [← hh.order ht,← hh.order xn,hx x rfl] at hv
  omega

theorem orders (h : Column P Q f J i) (s : Size f)
    (hi : i = 33 ∨ i = 77 ∨ i = 99) (hz : 0 < f.rootMultiplicity z) :
    f.rootMultiplicity z = 2 ∨ (f.rootMultiplicity z = 4 ∧ i = 99) ∨
      f.rootMultiplicity z = 6 := by
  have he := h.index.dvd (by omega) z
  have hu := s.bound z
  have h' : 2 ∣ f.rootMultiplicity z := by rcases hi with rfl|rfl|rfl <;> omega
  by_cases hx : f.rootMultiplicity z = 4
  · have hm := h.index.mem h.toFace (l := [2,4])
      (by simp only [List.mem_cons,List.not_mem_nil,or_false]; rintro _ (rfl|rfl)
          · exact ⟨0,s.origin⟩
          · exact ⟨z,hx⟩) 2
    rw [show candidates 2 2 3 22 9 [2,4] = [99] by decide +kernel,List.mem_singleton] at hm
    exact .inr (.inl ⟨hx,hm⟩)
  omega

theorem choices (h : Column P Q f J i) (s : Size f) (hz : f.rootMultiplicity z = k)
    (hk : k = 4 ∨ k = 6) :
    ∃ U V H : Plane K, ∃ p q d e : ℕ, ∃ L : K[X],
      Shifts 2 3 9 k (center z P) (center z Q) U V ∧ Chart U V 2 3 22 9 k ∧
      Tie U V 2 3 k p q ∧ Cut 2 3 22 9 k p q d e ∧ Split U V H 2 3 k p q ∧
      Orbits (GD.unitLeading (col H)) L q ((col H).rootMultiplicity 0) ∧
      (⟨p,q,d,e,(col H).rootMultiplicity 0,masses L⟩ : Choice) ∈
        (live 2 3 22 9 2 0 1 k).filter (compatible 2 3 22 i) := by
  have hp : Parent (center z P) 2 22 2 :=
    Cluster.index (D := 22) (l := [2]) h.monic.ne_zero (by decide : 0 < 2)
      one_ne_zero z (by rw [border_center,h.first,pow_comp,map_one,one_mul])
      (by simp only [List.mem_singleton]; rintro _ rfl; exact ⟨0,s.origin⟩)
  exact h.index.choices hz (h.toFace.chart hz (by omega)) hp
    (by rcases hk with rfl|rfl <;> decide +kernel)

omit [IsAlgClosed K] in
theorem position (ho : Orbits f L 1 m) (hl : l = m ∨ l ∈ masses L) :
    ∃ w, f.rootMultiplicity w = l := by
  rcases hl with rfl|hl
  · exact ⟨0,ho.order_zero⟩
  obtain ⟨w,hw,hv⟩ := (masses_mem L).mp hl
  have hn : w ≠ 0 := by
    rintro rfl
    exact ho.nz ((mem_roots ho.ne).mp (Multiset.mem_toFinset.mp hw))
  exact ⟨w,by rw [ho.order hn,pow_one,hv]⟩

end J2.ThreeNinetyEight.TwentyTwo
