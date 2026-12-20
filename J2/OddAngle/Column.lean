module

public import J2.OddAngle.Second
public import J2.TwoTen.Nine.Column
public import J2.Path.SingleOrbit
public import J2.Cover.Full

/-! # The two moments at index 21 and 24 in degree (200,300) -/

@[expose] public section
noncomputable section
namespace J2.OddAngle
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R H : Plane K}
    {f : K[X]} {J z v : K} {k : ℕ}

open TwoTen.Nine (square square_bound test_square)

/-- The ordinary pole gives the diagonal degree bound, which kills the
quadratic weight following the first linear translation. -/
theorem column (h : Branch P Q H z 100 2 3 80 20 5 1 20 4 k)
    (hk : 0 < k) (hk' : k < 20)
    (ht : ((Sieve.Edge.mk 80 20 5 1 20 4 k).corners 2 3).all (fun t =>
      decide (t.2.sum < k+k) && t.2.all fun j => decide (j ≤ 5 ∨ j = k)) = true)
    (test : ∀ {P Q : Plane K} {f : K[X]} {J z v : K},
      Face 2 3 20 4 20 P Q f J → f.rootMultiplicity z = k →
      Value (center z P) (center z Q) (2*k) 256 21 v →
      v ≠ 0 ∧ ((∀ a : K, Value (center z P) (center z (square z a*Q)) (2*k) 256 24 0) →
        False)) : False := by
  obtain ⟨_,_,_,_,g,_,_⟩ := Cover.full h (γ := 6) rfl rfl
  obtain ⟨hz,hl⟩ := h.single_orbit (l := 5) (by decide) ht
  have hn := pow_ne_zero 5 h.root_ne
  have h₀ := (Cover.positive_zero h).1
  have h₁ : ∀ a, a ≠ z^5 → (GD.unitLeading (col H)).rootMultiplicity a ≤ 4 := by
    obtain ⟨_,hh⟩ := g.clock
    intro a ha
    have := hh.no_resonance a
    have := hl a ha
    omega
  have plain {P Q R : Plane K} {J : K} (e : Data 2 3 20 4 20 6 P Q R (GD.unitLeading (col H)) J) :
      Value (center (z^5) P) (center (z^5) Q) (2*k) 256 21 (entry R 21 39) :=
    e.isolate_below hz hn hk h₀ h₁ (by decide) (by intro j hj hj'; constructor <;> omega)
  obtain ⟨U,V,_,e,hp,hq⟩ := g.equality_cap (by decide) (by decide) (z := z^5)
    (by omega) (by omega) (i := 21) rfl (test g.toFace hz (plain g)).1
  apply (test e.toFace hz (plain e)).2
  intro a
  obtain ⟨W,hw,he⟩ := Data.diagonal_test e.table.monic (by decide) hp hq
    (square_bound (z^5) a) (N := 256) (i := 24) (by decide)
  rw [← he]
  exact e.isolate_multiple hw hz hn hk h₀ h₁ (by decide)
    (by intro j hj hj'; constructor <;> omega)

theorem thirteen {B : ℕ} (h : Face 2 3 20 4 B P Q f J) (hz : f.rootMultiplicity z = 13)
    (hv : Value (center z P) (center z Q) 26 256 21 v) :
    v ≠ 0 ∧ ((∀ a : K, Value (center z P) (center z (square z a*Q)) 26 256 24 0) →
      False) := by
  obtain ⟨U,V,path,h',t⟩ := (h.chart hz (by decide)).forced (a := 3) (b := 2)
    (by decide +kernel) (by decide) rfl
  obtain ⟨F,hF,_⟩ := order_factor h.monic.ne_zero z
  rw [hz] at hF
  have hf := t.endForm h' path h.first h.second (h.centered z) hF (d := 1) rfl (by decide) rfl
  obtain ⟨L,hd,ht,hdiv⟩ := (hv.shifts (by decide) path).leading
    (by decide) t.ap t.bp t.first t.second (by decide) (by decide) hf.da
  have hn : (↑(2:ℕ):K)*J/↑(1:ℕ) ≠ 0 := by norm_num [h.jn]
  constructor
  · intro he
    exact first hf hn (by decide) (by decide) (by decide) hd hdiv (by rw [ht,he,zero_mul])
  intro hh
  obtain ⟨a,T,hw⟩ := path.carry
  obtain ⟨W,hW,hb⟩ := test_square z a (zoom 3 2 T)
  obtain ⟨M,hd',hr,hdiv'⟩ := hw.leading (hh a) (by decide) t.ap t.bp t.first t.second hW
    (by decide) (by decide) hf.da
  rw [hb] at hdiv'
  exact second hf hn (by decide) (by decide) (by decide) hd hdiv hd' hdiv' (hr.trans (zero_mul _))

theorem thirteen_column (h : Branch P Q H z 100 2 3 80 20 5 1 20 4 13) : False :=
  column h (by decide) (by decide) (by decide +kernel) thirteen

end J2.OddAngle
