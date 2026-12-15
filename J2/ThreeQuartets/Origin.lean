module

public import J2.OneNinetyTwo.Quartet
public import J2.Poles.SideFace
public import J2.Path.Column
public import J2.IntegralAxis.Lower

/-! # The crossing triple and common translations of the middle column -/

@[expose] public section
noncomputable section
namespace J2.ThreeQuartets
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V T W G : Plane K} {J u v w p q z a b : K}
    {f g L : K[X]} {D c m n i j l N : ℕ}

def AtOrigin (P Q : Plane K) (J : K) : Prop :=
  ∀ {v w : K}, Value P Q 12 300 15 v → Value Q (P^3) 16 300 62 w → TwinLaw J v w

theorem integral (hp : Bound (inward 2 1) P (-24)) (hq : Bound (inward 2 1) Q (-32))
    (hf : f ≠ 0) (hd : f.natDegree = 4) (hz : f.rootMultiplicity z = 3)
    (he : border (focus 2 1 12 P) = C p*f^3) (hg : border (focus 2 1 16 Q) = C q*f^4)
    (ha : a ≠ 0) (hu : (border P).coeff 12 = a^3) (ht : (border Q).coeff 16 = a^4)
    (hJ : J ≠ 0) (hj : localJac 36 48 P Q = MvPolynomial.C J*x K^79) : AtOrigin P Q J := by
  intro v w hv hw
  have h₁ : Bound (inward ↑(2:ℕ) ↑(1:ℕ)) P (-((↑(2:ℕ):ℤ)*↑(12:ℕ))) := hp
  have h₂ : Bound (inward ↑(2:ℕ) ↑(1:ℕ)) Q (-((↑(2:ℕ):ℤ)*↑(16:ℕ))) := hq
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

theorem lower (h : Face 3 4 12 5 12 P Q f J) (hz : f.rootMultiplicity 0 = 4)
    (hp : Level (dir 1 7) P 36) (ho : AtOrigin P Q J) :
    ∃ U V, Face 3 4 12 5 12 U V f J ∧ Level (dir 1 1) U 36 ∧
      Level (dir 1 1) V 48 ∧ AtOrigin U V J := by
  have ht := IntegralAxis.upper h (by decide) (by omega) (by omega) (by decide)
  obtain ⟨U,V,ho',hu,_,_,hl,hr⟩ := ht.lower_preserving (fun A B => AtOrigin A B J)
    (fun z hi h => h.shift z (by omega)) ho (by decide) hp
    (w := dir 0 0) (by simp [dir]) (d := 0) (e := 0)
    (by intro t _; simp [wt_dir]) (by intro t _; simp [wt_dir])
  exact ⟨U,V,⟨h.left,h.right,h.coprime,h.dp,h.bound,h.monic,h.degree,h.clock,hu.first,
    hu.second,h.jn,hu.equation⟩,hl,hr,ho'⟩

theorem original (h : Branch P Q H z 72 3 4 12 4 4 1 4 3 3)
    (s : PositiveSide P Q R 3 4 72 60 12 12 4 6 1 l 12 5)
    (g : Face 3 4 12 5 12 (MvPolynomial.C a*columnAt 6 36 P)
      (MvPolynomial.C b*columnAt 6 48 Q) (GD.unitLeading (col R)) J) :
    AtOrigin (MvPolynomial.C a*columnAt 6 36 P) (MvPolynomial.C b*columnAt 6 48 Q) J := by
  obtain ⟨p,q,_,_,h₁,h₂⟩ := h.powers
  have hp : Bound (mixed 6 1) P 36 := s.first.bound
  have hq : Bound (mixed 6 1) Q 48 := s.second.bound
  have hu : Bound (mixed ↑(4:ℕ) 1) P ↑(12:ℕ) := h.leading_left.bound
  have hv : Bound (mixed ↑(4:ℕ) 1) Q ↑(16:ℕ) := h.leading_right.bound
  obtain ⟨hp',hu'⟩ := hp.column_between (a := 2) (k := 12) hu rfl rfl
  obtain ⟨hq',hv'⟩ := hq.column_between (a := 2) (k := 16) hv rfl rfl
  obtain ⟨f,hf,hn⟩ := order_factor (GD.unit_monic s.col_ne).ne_zero 0
  rw [GD.unit_order s.col_ne,s.col_zero] at hf
  have hc : center (0:K) = AlgHom.id K (Plane K) := by ext i; fin_cases i <;> simp [center]
  intro v w
  refine integral (v := v) (w := w) (hp'.C_mul a) (hq'.C_mul b) h.col_ne h.col_degree h.col_order
    (p := a*p) (q := b*q) ?_ ?_ hn ?_ ?_ g.jn g.equation
  · change border (reindex (inward ↑(2:ℕ) 1) (-((↑(2:ℕ):ℤ)*↑(12:ℕ))) 1 _) = _
    rw [reindex_C_mul,hu',map_mul,border_C,columnAt,hu.border_reindex]
    change _*col (face _ _ P) = _
    rw [show face (mixed ↑(4:ℕ) 1) ↑(12:ℕ) P = _ from h₁,map_mul,col_C,map_pow,← mul_assoc,← map_mul]
  · change border (reindex (inward ↑(2:ℕ) 1) (-((↑(2:ℕ):ℤ)*↑(16:ℕ))) 1 _) = _
    rw [reindex_C_mul,hv',map_mul,border_C,columnAt,hv.border_reindex]
    change _*col (face _ _ Q) = _
    rw [show face (mixed ↑(4:ℕ) 1) ↑(16:ℕ) Q = _ from h₂,map_mul,col_C,map_pow,← mul_assoc,← map_mul]
  · simpa only [hc,AlgHom.id_apply] using centered_top g.first hf
  · simpa only [hc,AlgHom.id_apply] using centered_top g.second hf

theorem input (h : Branch P Q H z 72 3 4 12 4 4 1 4 3 3)
    (s : PositiveSide P Q R 3 4 72 60 12 12 4 6 1 l 12 5) :
    ∃ U V J, Face 3 4 12 5 12 U V (GD.unitLeading (col R)) J ∧
      Level (dir 1 1) U 36 ∧ Level (dir 1 1) V 48 ∧ AtOrigin U V J := by
  obtain ⟨a,b,J,_,_,g⟩ := s.coordinates
  obtain ⟨U,V,hh⟩ := lower g (by rw [GD.unit_order s.col_ne,s.col_zero])
    ((Cover.level (u := 6) (v := 1) (B := 12) (D := 12) (γ := 7) rfl rfl h.degrees.left s.first.bound).C_mul a) (original (a := a) (b := b) h s g)
  exact ⟨U,V,J,hh⟩

end J2.ThreeQuartets
