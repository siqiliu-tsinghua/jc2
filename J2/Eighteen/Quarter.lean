module

public import J2.Eighteen.Six
public import J2.Cover.Orbit
public import J2.Residue.ConjugatePair

/-! # The exchanged residue on the split into a sextuple and four triple roots -/

@[expose] public section
noncomputable section
namespace J2.Eighteen
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V B W : Plane K} {f g L : K[X]} {v w J z a b : K}
    {i j k m n l d c N : ℕ}

open Opposite

/-- All four nonzero centres have the same order-three contribution.
The orbit has trivial character at index seventeen. -/
theorem quarter (h : Chart P Q 2 3 24 3 18) (t : Tie P Q 2 3 18 5 4)
    (u : Cut 2 3 24 3 18 5 4 6 7) (s : Split P Q H 2 3 18 5 4)
    (ho : Orbits (GD.unitLeading (col H)) L 4 6) (hl : masses L = [3])
    (hv : Value Q (P^3) 54 800 73 0) : False := by
  have ha : AtIndex (focus 5 4 (3*18) Q) ((focus 5 4 (2*18) P)^3) (3*18) 300 17 0 :=
    hv.next_power (by decide) t.ap t.bp t.first t.second (by decide) (by decide)
  obtain ⟨B,R,hw,he⟩ := ha
  obtain ⟨hm,hd,_,⟨β,hβ,hq⟩⟩ := s.normalized t
  have hb := hw.border_of_degree (by decide) (hm.pow 3) (by rw [natDegree_pow,hd]) hβ hq
  have hn := s.col_ne t.bp
  obtain ⟨z,hz,hz'⟩ := Cluster.realize hn ho (show 3 ∈ masses L by simp [hl])
  have hz'' := (GD.unit_order hn z).trans hz'
  have h₀ := ho.order_zero
  have h₀' := (GD.unit_order hn 0).symm.trans h₀
  have hQ := t.second.focus_character_of_dvd (u := 3) (E := 2) t.bp (by decide) (by decide)
  have hP := (t.first.focus_character_of_dvd (u := 3) (E := 0) t.bp (by decide) (by decide)).pow 3
  have hzL := (ho.order hz).symm.trans hz''
  have horb (y : K) (hy : y^4 = z^4) : (GD.unitLeading (col H)).rootMultiplicity y = 3 := by
    have hy' : y ≠ 0 := by rintro rfl; exact pow_ne_zero 4 hz (hy.symm.trans (by norm_num))
    rw [ho.order hy',hy,hzL]
  have ht := Cover.orbit_zero hw hb hm hd ((rootMultiplicity_pos hm.ne_zero).mp (by omega))
    (by decide) hQ hP (by decide) (a := 3) (by decide) (by decide) (by decide)
    (by decide) hz hz'' horb (by
      intro y hy he'
      have hy' : y = 0 := by
        by_contra hy'
        have hh := Cover.two_orders ho.ne he'
        rw [ho.order hy'] at hy
        rw [← masses_total,hl,hzL] at hh
        change L.rootMultiplicity (y^4)+3 ≤ 3 at hh
        omega
      subst y
      rw [h₀]
      intro v hv'
      unfold center at hv'
      rw [map_pow] at hv'
      exact six (h.child t u s 0 h₀' (by decide)) ((grid_one _).zero_child t.first)
        ((grid_one _).zero_child t.second) hv') he
  unfold Vanishes at ht
  rw [map_pow] at ht
  exact triple (h.child t u s z hz' (by decide)) ht

end J2.Eighteen
