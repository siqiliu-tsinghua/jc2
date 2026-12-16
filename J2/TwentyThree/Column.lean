module

public import J2.TwentyThree.Mother
public import J2.TwentyThree.Ninth
public import J2.Seventeen.Moments
public import J2.Seventeen.Move

/-! # The marked root in a column with a cubic terminal substitution -/

@[expose] public section
noncomputable section
namespace J2.TwentyThree
open Polynomial Residue GD
open Seventeen (ramify row_le row_entry row_gap weight_y ramify_y Move Moments)

variable {K : Type*} [Field K] {P Q R : Plane K} {H f g s : K[X]} {u J : K}
    {m γ d i j k : ℕ}

structure Column (m γ : ℕ) (P Q R : Plane K) (H : K[X]) (J : K) : Prop
    extends Poles.Data 2 3 8 2 m γ P Q R H J where
  root : H.rootMultiplicity 0 = 23
  light : ∀ z : K, z ≠ 0 → H.rootMultiplicity z ≤ 3
  multiple : 23 < m
  size : m ≤ 32

/-- The marked root and the other multiplicities belong to the crossing face.
No condition on the full leading coefficient in the second variable is needed. -/
structure Marked (m : ℕ) (P Q : Plane K) (H : K[X]) (J : K) : Prop
    extends Poles.Face 2 3 8 2 m P Q H J where
  root : H.rootMultiplicity 0 = 23
  light : ∀ z : K, z ≠ 0 → H.rootMultiplicity z ≤ 3
  multiple : 23 < m
  size : m ≤ 32

theorem Column.marked (h : Column m γ P Q R H J) : Marked m P Q H J :=
  ⟨h.toFace,h.root,h.light,h.multiple,h.size⟩

structure Site (P Q : Plane K) (f g s : K[X]) (u J : K) : Prop where
  p : Bound (inward 1 3) P (-46)
  q : Bound (inward 1 3) Q (-69)
  equation : localJac 16 24 P Q = MvPolynomial.C J*x K^38
  jn : J ≠ 0
  term : Terminal 2 3 23 3 38 (border (ramify 46 P)) (border (ramify 69 Q)) f g u (3*J)
  jet : Angle f s

theorem Marked.site [CharZero K] [IsAlgClosed K] (h : Marked m P Q H J) :
    ∃ f g s, Site P Q f g s (H.coeff 23) J := by
  have ht := h.at_zero h.root (by decide)
  obtain ⟨U,W,path,_,t⟩ := ht.forced (by decide +kernel)
    (by decide : Nat.Coprime 1 3) (by decide)
  obtain ⟨hu,hw⟩ := path.trivial ht (by decide)
  subst U W
  obtain ⟨V,hv,_⟩ := order_factor h.monic.ne_zero 0
  rw [h.root,map_zero,sub_zero] at hv
  have hc : center (0:K) = AlgHom.id K (Plane K) := by
    ext i; fin_cases i <;> simp [center]
  have path' : Shifts 2 3 2 23 (center 0 P) (center 0 Q) P Q := by rw [hc]; exact .refl
  have he := t.endForm ht path' h.first h.second (n := 38)
    (by rw [hc,AlgHom.id_apply,AlgHom.id_apply]; exact h.equation)
    (g := V) (by simpa using hv) (d := 1) rfl (by decide) rfl
  have hd : EndForm 2 3 23 3 (border (ramify 46 P)) (border (ramify 69 Q))
      (H.coeff 23) (3*J) := by
    rw [hv,show 23 = 0+23 by rfl,coeff_X_pow_mul,coeff_zero_eq_eval_zero]
    simpa [initialCol,ramify] using he
  obtain ⟨f,g,hh⟩ := hd.compress (q := 38) (mul_ne_zero (by norm_num) h.jn)
    (by decide) (by decide) (by decide) rfl
  obtain ⟨s,hs⟩ := angle hh
  exact ⟨f,g,s,t.first,t.second,h.equation,h.jn,hh,hs⟩

theorem Marked.tilt [CharZero K] [IsAlgClosed K] (h : Marked m P Q H J) :
    (Seventeen.row 46 1 P).coeff 47 ≠ 0 := by
  obtain ⟨S,hs⟩ := h.clock
  have hn := mother (c := 2) hs h.root h.light (h.degree.symm ▸ h.multiple)
    (h.degree.le.trans h.size)
  obtain ⟨T,ht,hu⟩ := order_factor h.monic.ne_zero 0
  rw [h.root,map_zero,sub_zero] at ht
  rw [ht,show 24 = 1+23 by rfl,coeff_X_pow_mul] at hn
  obtain ⟨_,_,_,a⟩ := h.site
  rw [row_entry (d := 46) (i := 1) (j := 47) (k := 0) a.p rfl,entry,← border_coeff,h.first,ht,mul_pow,← pow_mul,
    show 47 = 1+23*2 by rfl,coeff_X_pow_mul,sq]
  rw [← coeff_zero_eq_eval_zero] at hu
  norm_num [Seventeen.convolution,Finset.sum_range_succ]
  rw [mul_comm (T.coeff 1),← two_mul]
  exact mul_ne_zero (by norm_num) (mul_ne_zero hu hn)

end J2.TwentyThree
