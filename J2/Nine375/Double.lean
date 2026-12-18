module

public import J2.Nine375.Tests
public import J2.GD.Four45
public import J2.Poles.Angle
public import J2.Poles.NestedSplit
public import J2.Residue.ScaleZero
public import J2.Residue.TwoValues
public import J2.Residue.ConjugatePair
public import J2.Cover.Recover
public import J2.OneFifty.Endgame

/-! # The two quadruple roots on the first double cover -/

@[expose] public section
noncomputable section
namespace J2.Nine375
open Polynomial Residue Poles
open scoped Classical

open Cluster
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H U V W G : Plane K} {z a b v J : K} {f L : K[X]} {i p w N : ℕ}

theorem double_four (h : Face 4 5 21 7 9 P Q f J)
    (ho : Orbits f L 2 1) (hl : Opposite.masses L = [4])
    (hp : Cover.Character 1 2 0 P) (hq : Cover.Character 1 2 1 Q)
    (hv : AtIndex P Q 36 320 26 0) : False := by
  obtain ⟨z,hz,hk,_⟩ := ho.one_class hl
  have hw : f.rootMultiplicity (-z) = 4 := by
    rw [ho.order (neg_ne_zero.mpr hz),neg_sq,← ho.order hz,hk]
  obtain ⟨B,R,ht,he⟩ := hv
  have hb := ht.border_of_degree (by decide) (h.monic.pow 4) (by rw [natDegree_pow,h.degree])
    one_ne_zero (by rw [map_one,one_mul,h.first])
  have hn := (neg_ne_self.mpr hz).symm
  obtain ⟨v,hv,hw'⟩ := ht.opposing hb h.monic h.degree hk hw hn (by
      intro t h₁ h₂
      have := three_orders h.monic.ne_zero h₁ h₂ hn
      rw [hk,hw,h.degree] at this
      omega)
    (by decide) (by decide) (by decide) (by decide) h.source (by decide) (by decide) he
  have ha := Cover.agree hp hq (by decide) (a := 1) (by decide) (by decide) (by decide)
    (by decide) hz (neg_sq z) hv hw'
  have hz' : v = 0 := by linear_combination ha/2
  obtain ⟨G,hG,_⟩ := order_factor h.monic.ne_zero z
  rw [hk] at hG
  obtain ⟨A,B,T,form,hd,hr,hdiv⟩ := (h.chart hk (by decide)).contribution
    h.first h.second (h.centered z) (a := 26) (b := 5) (d := 1)
    (by decide +kernel) (by decide) rfl rfl (by decide) rfl (by decide) hG hv
  exact GD.four_residue form (by norm_num [h.jn]) hd hdiv (by rw [hr,hz',zero_mul])

theorem half (h : Chart P Q 4 5 15 4 9) (t : Tie P Q 4 5 9 1 2)
    (c : Cut 4 5 15 4 9 1 2 21 7) (s : Split P Q H 4 5 9 1 2)
    (ho : Orbits (GD.unitLeading (col H)) L 2 1) (hl : Opposite.masses L = [4])
    (hv : Tests P Q) : False := by
  obtain ⟨a,b,J,ha,_,g⟩ := normalized_child h t c s
  exact double_four g ho hl
    ((t.first.focus_character_of_dvd (u := 1) (E := 0) t.bp (by decide) (by decide)).scale a)
    ((t.second.focus_character_of_dvd (u := 1) (E := 1) t.bp (by decide) (by decide)).scale b)
    ((hv.second.next (j := 26) (M := 320) (by decide) t.ap t.bp
      t.first t.second (by decide) (by decide)).scale_zero ha b)

end J2.Nine375
