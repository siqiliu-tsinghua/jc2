module

public import J2.Seventeen.Lift
public import J2.Poles.SingleMoment

/-! # A common column for the direct seventeenfold corner -/

@[expose] public section
noncomputable section
namespace J2.Seventeen
open Polynomial Residue GD

variable {K : Type*} [Field K] {P Q R : Plane K} {H f g s : K[X]} {u J : K}
    {m γ d i j k : ℕ}

abbrev ramify (d : ℕ) (P : Plane K) := reindex (inward 1 3) (-(d:ℤ)) 1 P
abbrev row (d i : ℕ) (P : Plane K) := coeffX (ramify d P) i

structure Column (m γ : ℕ) (P Q R : Plane K) (H : K[X]) (J : K) : Prop
    extends Poles.Data 2 3 6 2 m γ P Q R H J where
  root : H.rootMultiplicity 0 = 17
  light : ∀ z : K, z ≠ 0 → H.rootMultiplicity z ≤ 2
  multiple : 17 < m

/-- The marked root and the other multiplicities belong to the crossing face.
No condition on the full leading coefficient in the second variable is needed. -/
structure Marked (m : ℕ) (P Q : Plane K) (H : K[X]) (J : K) : Prop
    extends Poles.Face 2 3 6 2 m P Q H J where
  root : H.rootMultiplicity 0 = 17
  light : ∀ z : K, z ≠ 0 → H.rootMultiplicity z ≤ 2
  multiple : 17 < m

theorem Column.marked (h : Column m γ P Q R H J) : Marked m P Q H J :=
  ⟨h.toFace,h.root,h.light,h.multiple⟩

structure Site (P Q : Plane K) (f g s : K[X]) (u J : K) : Prop where
  p : Bound (inward 1 3) P (-34)
  q : Bound (inward 1 3) Q (-51)
  equation : localJac 12 18 P Q = MvPolynomial.C J*x K^28
  jn : J ≠ 0
  term : Terminal 2 3 17 3 28 (border (ramify 34 P)) (border (ramify 51 Q)) f g u (3*J)
  jet : Angle f s

theorem row_coeff (hp : Bound (inward 1 3) P (-(d:ℤ))) (i j : ℕ) :
    (row d i P).coeff j = entry (zoom 1 3 P) (i+d) j := by
  rw [coeffX_coeff,zoom_eq hp,entry_pad]
  rfl

theorem row_entry (hp : Bound (inward 1 3) P (-(d:ℤ))) (he : i+d = 3*k+j) :
    (row d i P).coeff j = entry P k j := by
  rw [row_coeff hp,he,← entry_zoom 1 (by decide : 0 < 3) P]
  simp only [one_mul]

theorem row_gap (hp : Bound (inward 1 3) P (-(d:ℤ))) (he : ¬i+d ≡ j [MOD 3]) :
    (row d i P).coeff j = 0 := by
  rw [row_coeff hp]
  exact entry_zoom_zero _ (by decide : 0 < 3) (by simpa using he)

theorem row_le (hp : Bound (inward 1 3) P (-(d:ℤ))) (i : ℕ) :
    (row d i P).natDegree ≤ i+d := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [row_coeff hp,← slice_coeff,slice_zoom]
  exact X_pow_dvd_iff.mp (dvd_mul_right _ _) _ (by omega)

theorem Marked.site [CharZero K] [IsAlgClosed K] (h : Marked m P Q H J) :
    ∃ f g s, Site P Q f g s (H.coeff 17) J := by
  have ht := h.at_zero h.root (by decide)
  obtain ⟨U,W,path,_,t⟩ := ht.forced (by decide +kernel)
    (by decide : Nat.Coprime 1 3) (by decide)
  obtain ⟨hu,hw⟩ := path.trivial ht (by decide)
  subst U W
  obtain ⟨V,hv,_⟩ := order_factor h.monic.ne_zero 0
  rw [h.root,map_zero,sub_zero] at hv
  have hc : center (0:K) = AlgHom.id K (Plane K) := by
    ext i; fin_cases i <;> simp [center]
  have path' : Shifts 2 3 2 17 (center 0 P) (center 0 Q) P Q := by rw [hc]; exact .refl
  have he := t.endForm ht path' h.first h.second (n := 28)
    (by rw [hc,AlgHom.id_apply,AlgHom.id_apply]; exact h.equation)
    (g := V) (by simpa using hv) (d := 1) rfl (by decide) rfl
  have hd : EndForm 2 3 17 3 (border (ramify 34 P)) (border (ramify 51 Q))
      (H.coeff 17) (3*J) := by
    rw [hv,show 17 = 0+17 by rfl,coeff_X_pow_mul,coeff_zero_eq_eval_zero]
    simpa [initialCol,ramify] using he
  obtain ⟨f,g,hh⟩ := hd.compress (q := 28) (mul_ne_zero (by norm_num) h.jn)
    (by decide) (by decide) (by decide) rfl
  obtain ⟨s,hs⟩ := angle hh
  exact ⟨f,g,s,t.first,t.second,h.equation,h.jn,hh,hs⟩

end J2.Seventeen
