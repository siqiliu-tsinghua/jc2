module

public import J2.Twin107.Angle
public import J2.Twin107.Input
public import J2.OrbitNines.Read

/-! # The leading coefficients of weighted residues at either ninefold root -/

@[expose] public section
noncomputable section
namespace J2.Twin107
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] {P Q U V R H : Plane K} {z b v J u : K}
    {f g A B F W : K[X]} {i j m k l : ℕ} {p : Fin 2 → K}

theorem early (h : Tie (center z P) (center z Q) 2 3 9 1 2)
    (hf : (X-C z)^l ∣ f) (hl : l ≤ 6)
    (hv : Value (center z P) (center z (vertical f*Q)) 18 100 i v)
    (hi : 2*i < 10+l) : v = 0 := by
  by_contra hn
  obtain ⟨g,hg⟩ := hf
  have hh := (OrbitNines.weighted h hg).1
  rw [← Nat.cast_mul] at hh
  have := hv.zoom_min hn (by decide) h.ap h.bp h.first (Dvd.intro _ (zoom_eq hh).symm)
    (by omega)
  omega

variable [CharZero K] [IsAlgClosed K]

theorem Model.values (h : Model P Q R f J p) (j : Fin 2) (hg : g.eval (p j) ≠ 0) :
    ∃ r : ℕ → K, delta r ≠ 0 ∧ ∀ {l i : ℕ} {v : K} {A : K[X]}, A = (X-C (p j))^l*g →
      2*i = 10+l → i ≤ 7 →
      Value (center (p j) P) (center (p j) (vertical A*Q)) 18 100 i v → v = r i := by
  let t := h.tie j
  obtain ⟨F,hF,_⟩ := order_factor h.monic.ne_zero (p j)
  rw [h.order j] at hF
  have hh := t.endForm (h.chart (h.order j) (by decide)) .refl h.first h.second
    (h.centered _) hF (d := 1) rfl (by decide) rfl
  obtain ⟨r,hr,hs⟩ := angle hh (by norm_num [h.jn]) hg
  refine ⟨r,hr,?_⟩
  intro l i v A hf hi hi' hv
  obtain ⟨hb,he⟩ := OrbitNines.weighted t hf
  obtain ⟨W,hW,hw,hdiv⟩ := hv.leading (by decide) t.ap t.bp t.first hb
    (by omega) (by omega) hh.da
  rw [he] at hdiv
  apply hs hi hi'
  refine ⟨W,?_,?_,hdiv⟩
  · rw [hh.da]
    by_cases h₀ : W = 0
    · rw [h₀,natDegree_zero]; decide
    exact (natDegree_lt_iff_degree_lt h₀).mpr (by simpa using hW)
  rw [← coeff_natDegree,hh.da]
  exact hw

end J2.Twin107
