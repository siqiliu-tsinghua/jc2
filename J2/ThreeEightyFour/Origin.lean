module

public import J2.OneNinetyTwo.Quartet
public import J2.Poles.SideFace
public import J2.Path.Column
import J2.OneFortyFour.Column
import J2.CommonRow.Crossing
public import J2.CommonRow.Lower

/-! # The middle column at height 24 and the crossing with the original triple -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Quartets
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V T W G : Plane K} {J u v w p q z a b : K}
    {f g L : K[X]} {D c m n i j l N : ℕ}

def AtOrigin (P Q : Plane K) (J : K) : Prop :=
  ∀ {v w : K}, Value P Q 12 400 30 v → Value Q (P^3) 16 400 125 w → TwinLaw J v w

theorem integral (hp : Bound (inward 5 1) P (-60)) (hq : Bound (inward 5 1) Q (-80))
    (hf : f ≠ 0) (hd : f.natDegree = 4) (hz : f.rootMultiplicity z = 3)
    (he : border (focus 5 1 12 P) = C p*f^3) (hg : border (focus 5 1 16 Q) = C q*f^4)
    (ha : a ≠ 0) (hu : (border P).coeff 12 = a^3) (ht : (border Q).coeff 16 = a^4)
    (hJ : J ≠ 0) (hj : localJac 72 96 P Q = MvPolynomial.C J*x K^160) : AtOrigin P Q J := by
  intro v w hv hw
  have h₁ : Bound (inward ↑(5:ℕ) ↑(1:ℕ)) P (-((↑(5:ℕ):ℤ)*↑(12:ℕ))) := hp
  have h₂ : Bound (inward ↑(5:ℕ) ↑(1:ℕ)) Q (-((↑(5:ℕ):ℤ)*↑(16:ℕ))) := hq
  have hs := inward_source hp hq hj
  rw [Int.cast_one,one_mul J] at hs
  exact OneNinetyTwo.satellite (GD.unit_monic hf) ((GD.unit_degree hf).trans hd)
    ((GD.unit_order hf z).trans hz) ha
    (border_from_top hf hd he ((h₁.initial_top (by decide)).trans hu))
    (border_from_top hf hd hg ((h₂.initial_top (by decide)).trans ht)) hJ hs
    (hv.next (by decide) (by decide) (by decide) h₁ h₂ (by decide) (by decide))
    (hw.next_power (by decide) (by decide) (by decide) h₁ h₂ (by decide) (by decide))

omit [CharZero K] [IsAlgClosed K] in
theorem AtOrigin.shift (h : AtOrigin P Q J) (z : K) (hi : 0 < i) :
    AtOrigin (subst (x K) (shiftY i z) P) (subst (x K) (shiftY i z) Q) J := by
  intro v w hv hw
  have hs (U : Plane K) :
      subst (x K) (shiftY i (-z)) (subst (x K) (shiftY i z) U) = U := by
    simp [shiftY,subst_subst,subst_id]
  apply h
  · simpa only [hs] using hv.shift (by decide) hi (-z)
  simpa only [map_pow,hs] using hw.shift (by decide) hi (-z)

theorem original (h : Branch P Q H z 96 3 4 12 4 4 1 4 3 3)
    (s : PositiveSide P Q R 3 4 96 84 12 12 4 9 1 l 24 8)
    (g : Face 3 4 24 8 12 (MvPolynomial.C a*columnAt 9 72 P)
      (MvPolynomial.C b*columnAt 9 96 Q) (GD.unitLeading (col R)) J) :
    AtOrigin (MvPolynomial.C a*columnAt 9 72 P) (MvPolynomial.C b*columnAt 9 96 Q) J := by
  obtain ⟨p,q,_,_,h₁,h₂⟩ := h.powers
  have hp : Bound (mixed 9 1) P 72 := s.first.bound
  have hq : Bound (mixed 9 1) Q 96 := s.second.bound
  have hu : Bound (mixed ↑(4:ℕ) 1) P ↑(12:ℕ) := h.leading_left.bound
  have hv : Bound (mixed ↑(4:ℕ) 1) Q ↑(16:ℕ) := h.leading_right.bound
  obtain ⟨hp',hu'⟩ := hp.column_between (a := 5) (k := 12) hu rfl rfl
  obtain ⟨hq',hv'⟩ := hq.column_between (a := 5) (k := 16) hv rfl rfl
  obtain ⟨f,hf,hn⟩ := order_factor (GD.unit_monic s.col_ne).ne_zero 0
  rw [GD.unit_order s.col_ne,s.col_zero] at hf
  have hc : center (0:K) = AlgHom.id K (Plane K) := by ext i; fin_cases i <;> simp [center]
  intro v w
  refine integral (v := v) (w := w) (hp'.C_mul a) (hq'.C_mul b) h.col_ne h.col_degree h.col_order
    (p := a*p) (q := b*q) ?_ ?_ hn ?_ ?_ g.jn g.equation
  · change border (reindex (inward ↑(5:ℕ) 1) (-((↑(5:ℕ):ℤ)*↑(12:ℕ))) 1 _) = _
    rw [reindex_C_mul,hu',map_mul,border_C,columnAt,hu.border_reindex]
    change _*col (face _ _ P) = _
    rw [show face (mixed ↑(4:ℕ) 1) ↑(12:ℕ) P = _ from h₁,map_mul,col_C,map_pow,← mul_assoc,← map_mul]
  · change border (reindex (inward ↑(5:ℕ) 1) (-((↑(5:ℕ):ℤ)*↑(16:ℕ))) 1 _) = _
    rw [reindex_C_mul,hv',map_mul,border_C,columnAt,hv.border_reindex]
    change _*col (face _ _ Q) = _
    rw [show face (mixed ↑(4:ℕ) 1) ↑(16:ℕ) Q = _ from h₂,map_mul,col_C,map_pow,← mul_assoc,← map_mul]
  · simpa only [hc,AlgHom.id_apply] using centered_top g.first hf
  · simpa only [hc,AlgHom.id_apply] using centered_top g.second hf

theorem input (h : Branch P Q H z 96 3 4 12 4 4 1 4 3 3)
    (s : PositiveSide P Q R 3 4 96 84 12 12 4 9 1 l 24 8) :
    ∃ U V J, Exterior 3 4 24 8 12 150 2 U V (GD.unitLeading (col R)) J ∧
      AtOrigin U V J ∧ Level (dir 1 2) U 36 ∧ Level (dir 1 2) V 48 := by
  obtain ⟨a,b,J,ha,hb,g⟩ := s.coordinates
  have hz : (GD.unitLeading (col R)).rootMultiplicity 0 = 4 := by
    rw [GD.unit_order s.col_ne,s.col_zero]
  obtain ⟨i,hi⟩ := CommonRow.index g (z := 0) (by omega) (by omega)
  have hx := hi.crossing (a := 5) h s.first.bound s.second.bound ha hb hz rfl rfl
    (by decide) (by decide)
  obtain rfl : i = 150 := by omega
  have ht : Exterior 3 4 24 8 12 150 2 (MvPolynomial.C a*columnAt 9 72 P)
      (MvPolynomial.C b*columnAt 9 96 Q) (GD.unitLeading (col R)) J :=
    ⟨g,hi,rfl,by decide,⟨0,by omega,by omega⟩,by intro j h₁ h₂ h₃; omega⟩
  have hl := (Cover.level (u := 9) (v := 1) (B := 12) (D := 24) (γ := 10)
    rfl rfl h.degrees.left s.first.bound).C_mul a
  obtain ⟨U,V,hh⟩ := ht.lower (fun A B => AtOrigin A B J) (fun z hi h => h.shift z (by omega))
    (original (a := a) (b := b) h s g) (by decide) hl
  exact ⟨U,V,J,hh⟩

end J2.ThreeEightyFour.Quartets
