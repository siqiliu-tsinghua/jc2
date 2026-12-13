module

public import J2.TwoTwentyFive.Plain
public import J2.Residue.TwoCenters
public import J2.Residue.RationalWeight
public import J2.Poles.EqualityCap

/-! # The weighted residue of the two triples at (90,225) -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyFive
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R : Plane K}
    {f : Polynomial K} {J z : K}

namespace Fourth

theorem isolate (h : Data 2 5 9 7 9 11 P Q R f J) (hp : Level (dir 1 1) P 18)
    (hq : Level (dir 1 1) Q 45) (hn : z ≠ 0) (hz : f.rootMultiplicity z = 3)
    (hl : ∀ t, t^2 ≠ z^2 → f.rootMultiplicity t ≤ 1) (h₀ : 0 < f.rootMultiplicity 0)
    (G : Plane K) (hb : Bound (dir 1 1) G 3)
    (ho : Silent (P^2) (G*Q) 4 (f.rootMultiplicity (-z)) 120 14 (-z)) :
    Value (center z (P^2)) (center z (G*Q)) 12 120 14 0 := by
  have h₂ : Level (dir 1 1) (P^2) (2*18) := by
    unfold Level
    rw [Nat.cast_mul,mul_assoc]
    exact hp.pow 2
  obtain ⟨W,hw,he⟩ := Data.diagonal_test (h.table.monic.pow 2) (by decide) h₂ hq hb
    (N := 120) (i := 14) (by decide)
  have hf : border (P^2) = f^4 := by rw [map_pow,h.first,← pow_mul]
  obtain ⟨w,he',hv⟩ := hw.gather (r := 4) (m := 9) hf h.monic h.degree
    ((rootMultiplicity_pos h.monic.ne_zero).mp h₀) (by decide) (by decide : 14 < 120)
    (xs := [z]) (by simp [hn.symm]) (by intro t ht; rw [List.mem_singleton.mp ht,hz]; decide) (by
      intro t ht hne
      by_cases hsq : t^2 = z^2
      · rcases eq_or_eq_neg_of_sq_eq_sq t z hsq with rfl|rfl
        · exact False.elim (hne (by simp))
        exact ho
      rw [show f.rootMultiplicity t = 1 by have := hl t hsq; omega]
      rintro v ⟨_,_,hR,hB,hv⟩
      by_contra hx
      exact absurd (hR.rational_weight (by decide) hB (by decide : 14+2*(2*(2*9)) < 120)
        (hv.trans_ne hx) (((h.source.multiple G).denominator (by decide : 0 < 2)).centered t)
        (by decide)) (by decide))
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,he] at he'
  simpa only [hz,he'] using hv z (by simp)

theorem column (h : Data 2 5 9 7 9 11 P Q R f J) (hp : Level (dir 1 1) P 18)
    (hq : Level (dir 1 1) Q 45) (hn : z ≠ 0) (hz : f.rootMultiplicity z = 3)
    (hw : f.rootMultiplicity (-z) = 3) (hl : ∀ t, t^2 ≠ z^2 → f.rootMultiplicity t ≤ 1)
    (h₀ : 0 < f.rootMultiplicity 0) : False := by
  obtain ⟨U,V,path,h',t⟩ := (h.chart hz (by decide)).forced
    (a := 14) (b := 5) (by decide +kernel) (by decide) rfl
  obtain ⟨M,N,path',_,u⟩ := (h.chart hw (by decide)).forced
    (a := 14) (b := 5) (by decide +kernel) (by decide) rfl
  obtain ⟨a,b,T,ht⟩ := path.carry_denominator
  obtain ⟨c,d,S,hs⟩ := path'.carry_denominator
  have hv := isolate h hp hq hn hz hl h₀ _ (Cubic.bound z (-z) a b c) (by
    rw [hw]
    intro v hv
    exact Carry.early (@hs 2) hv (by decide) u.ap u.bp (u.first.inward_power 2) u.second
      (Cubic.other z (-z) a b c _) (by decide) (by decide))
  have hne : z ≠ -z := by intro he; exact hn (by linear_combination he/2)
  obtain ⟨W,hW,hB⟩ := Cubic.selected hne a b c T
  obtain ⟨L,hn',hj⟩ := h'.equation
  have ha := h'.first.column_degree t.ap t.bp t.first
  have hb := h'.second.column_degree t.ap t.bp t.second
  have he := t.end_eqn hj (d := 3) rfl (by decide) rfl
  obtain ⟨D,hd,hr,hdiv⟩ := Carry.leading (@ht 2) hv (by decide) t.ap t.bp (t.first.inward_power 2)
    t.second hW rfl (by decide)
    (by rw [t.first.initial_power,Polynomial.natDegree_pow]; exact congrArg (2*·) ha)
  rw [hB,t.first.initial_power] at hdiv
  exact GD.linear_residue (A := initialCol U 14 5 6) (B := initialCol V 14 5 15)
    (q := 4) (d := 1) (w := 1) (p := 1) (j := 2) (e := 1)
    ha hb (fun _ => t.first.initial_gap t.coprime) (fun _ => t.second.initial_gap t.coprime)
    he (by norm_num [hn']) (by decide) (by decide) (by decide) (by decide)
    (by decide) rfl (by decide) (by decide) (by decide) (by decide) rfl (by decide) rfl hd
    (by simpa using hdiv) (hr.trans (zero_mul _))

end Fourth

theorem fourth (h : Branch P Q R z 45 2 5 36 9 9 2 9 7 3) : False := by
  obtain ⟨_,_,_,_,g,hu,hv⟩ := Cover.full h (γ := 11) rfl rfl
  obtain ⟨a,ha,hz,hl⟩ := Cover.orbit h
  obtain ⟨h₀,h₁⟩ := Cover.positive_zero h
  have hs : ∀ t, t^2 ≠ a^2 → (GD.unitLeading (col R)).rootMultiplicity t ≤ 1 := by
    intro t ht
    by_cases he : t = 0
    · subst t; omega
    have := hl t he ht
    omega
  have hi := Fourth.plain g hu hv ha hz hs h₀
  have hr := hz a rfl
  obtain ⟨_,_,_,g',hp,hq⟩ := g.equality_cap (by decide) (by decide) (z := a)
    (by omega) (by omega) (i := 28) rfl hi
  exact Fourth.column g' hp hq ha hr (hz _ (neg_sq _)) hs h₀

end J2.TwoTwentyFive
