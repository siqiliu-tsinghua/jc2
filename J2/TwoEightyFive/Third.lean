module

public import J2.Eightfold.AngleLaw
public import J2.Poles.Face
public import J2.Residue.Select
public import J2.Path.SingleOrbit
public import J2.Cover.Full

/-! # The single eightfold root with angular denominator three -/

@[expose] public section
noncomputable section
namespace J2.TwoEightyFive
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H : Plane K} {f : Polynomial K} {z J : K}
    {D c B γ a i j l E F : ℕ}

/-- Only the denominator of the slope enters the angular equation. -/
theorem eight_residue (h : Face 2 3 D c B P Q f J)
    (hz : f.rootMultiplicity z = 8)
    (hs : Sieve.children 2 3 D c 8 (Sieve.survives 2 3 8) = false)
    (hk : D < c*8) (ha : a.Coprime 3) (hd : 3*D = a*8+1)
    (he : 3*(5*D-c) = a*39) (hi : i = 3*a) (hn : 40*a+1 ≤ 3*128)
    (hv : Value (center z P) (center z Q) 16 128 i 0) : False := by
  obtain ⟨U,V,path,h',t⟩ := (h.chart hz hk).forced hs ha he
  obtain ⟨g,hg,hu⟩ := order_factor h.monic.ne_zero z
  rw [hz] at hg
  have form := t.endForm h' path h.first h.second (h.centered z) hg hd (by decide) (by omega)
  obtain ⟨T,hd',hr,ht⟩ := (hv.shifts (by decide) path).leading (by decide) t.ap t.bp
    t.first t.second (by omega) (by omega) form.da
  have hJ : (3:ℕ) * J / (1:ℕ) ≠ (0:K) := by simp [h.jn]
  exact (Eightfold.Angle.law form hu hJ (by norm_cast at hd' ⊢) hr ht).nonzero hJ rfl

/-- The reverse chart gives a strict inequality for the global residue.
On the original chart all other roots lie below the local pole threshold. -/
theorem single (h : Data 2 3 D c B γ P Q R f J)
    (hz : f.rootMultiplicity z = 8) (hl : ∀ t, t ≠ z → f.rootMultiplicity t ≤ l)
    (hs : Sieve.children 2 3 D c 8 (Sieve.survives 2 3 8) = false)
    (hk : D < c*8) (ha : a.Coprime 3) (hd : 3*D = a*8+1)
    (he : 3*(5*D-c) = a*39) (hi : i = 3*a) (hn : 40*a+1 ≤ 3*128)
    (hb : 16 < 2*B) (hj : i+j+(2*B-1)*γ = 3*B*γ)
    (he' : 2*D+E = 2*B*γ) (hf' : 3*D+F = 3*B*γ)
    (hc : ((γ:ℤ)-c)*↑(2*B:ℕ) ≤ E) (ht : ((E:ℤ)+j-F)*↑(2*B:ℕ) < E)
    (hu : i+2*(2*D) < 128)
    (hx : ∀ k ≤ l, (c:ℤ)*↑(2*k:ℕ) ≤ ↑(2*D:ℕ) ∧
      ((↑(2*D:ℕ):ℤ)+i-↑(3*D:ℕ))*↑(2*k:ℕ) < ↑(2*D:ℕ)) : False := by
  have hr : entry R i (2*B-1) = 0 := by
    rw [← h.table.reverse_entry hj]
    by_contra hn'
    have h' := h.table.source h.source (by have := h.bound; omega) he' hf'
    exact ht.not_ge ((h.table.reverse (j+2*E+1)).global_weight (by omega) (by omega) hn' h' hc)
  apply eight_residue h.toFace hz hs hk ha hd he hi hn
  rw [← hr]
  apply (h.table.forward 128).select (by rw [h.first,order_pow h.monic.ne_zero,hz]) (by decide) hb hu h.source
  intro t hn' _
  rw [h.first,order_pow h.monic.ne_zero]
  exact hx _ (hl _ hn')

theorem third (h : Branch P Q H z 95 2 3 76 19 5 1 19 4 8) : False := by
  obtain ⟨hz,hl⟩ := h.single_orbit (l := 4) (by decide) (by decide +kernel)
  obtain ⟨_,_,_,_,g,_,_⟩ := Cover.full h (γ := 6) rfl rfl
  exact single g hz hl (by decide +kernel) (by decide) (a := 7) (by decide) rfl rfl
    (i := 21) rfl (by decide) (by decide) (j := 99) rfl (E := 190) rfl (F := 285) rfl
    (by decide) (by decide) (by decide) (by intros; omega)

end J2.TwoEightyFive
