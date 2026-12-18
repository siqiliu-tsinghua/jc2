module

public import J2.Cover.Full
public import J2.Residue.RamifiedGap
public import J2.Residue.Ceiling
public import J2.Path.SideValues

/-! # Propagating a sharp pole of consecutive degrees through one ramified side -/

@[expose] public section
noncomputable section
namespace J2.PositiveSide
open Polynomial Residue

variable {K : Type*} [Field K] {P Q H L R : Plane K} {z : K} {A : Polynomial K}
    {M B g m b u v l D c d n : ℕ}

theorem ramified_change {w E : ℕ} (a : K)
    (hs : Bound (mixed u v) P (↑(n*D:ℕ)))
    (hw : Bound (mixed ↑w ↑(1:ℕ)) P (↑(n*E:ℕ)))
    (he : D = v*E+d*B) (hg : u = v*w+d) :
    let U := MvPolynomial.C a*reindex (mixed u v) (↑(n*D:ℕ)) 1 P
    Bound (inward d ↑(1:ℕ)) U (-((d:ℤ)*↑(n*B:ℕ))) ∧
    reindex (inward d ↑(1:ℕ)) (-((d:ℤ)*↑(n*B:ℕ))) 1 U =
      ramify v (MvPolynomial.C a*reindex (mixed ↑w ↑(1:ℕ)) (↑(n*E:ℕ)) 1 P) := by
  obtain ⟨h₁,h₂⟩ := hs.ramified_gap (w := w) (d := d) (m := n*B) hw
    (by rw [he]; ring) hg
  refine ⟨h₁.C_mul _,?_⟩
  rw [reindex_C_mul,map_mul,ramify_C]
  exact congrArg (MvPolynomial.C a * ·) h₂

variable [CharZero K] [IsAlgClosed K]

theorem sharp_order {w E C' l' r k q : ℕ} (h : Branch P Q H z g r (r+1) M B w 1 E C' k)
    (s : PositiveSide P Q L r (r+1) g m b M B u v l D c)
    (hd : 0 < d) (hu : u = v*w+d) (he : D = v*E+d*B)
    (hc : SideVanish K r (r+1) D c l' (D+d)) (hl : d*l < D) (hB : 0 < B) (hb : B < b)
    (hq : E ≤ q)
    (first : ∀ {U V : Plane K} {J : K},
      Poles.Face r (r+1) E C' B U V (GD.unitLeading (col H)) J →
      ∀ T W, Piece U V T W (r*B) q → ∀ i, i < E → entry W i (r*B-1) = 0)
    (last : ∀ {U V : Plane K} {J w : K},
      Poles.Face r (r+1) E C' B U V (GD.unitLeading (col H)) J → 0 < v →
      AtIndex (ramify v U) (ramify v V) (r*B) (v*q) (v*E) w → w ≠ 0)
    (hp : Top (axis 1) P (↑(r*b:ℕ))) (hr : Fraction P Q (r*b) A R)
    (hn : A*slice P (r*b) ≠ 0)
    (hmass : ∀ t : K, t ≠ 0 → (col L).rootMultiplicity t ≤ l') :
    slice R (r*b-1) ≠ 0 ∧
      (A*slice P (r*b)).rootMultiplicity 0 ≤ (slice R (r*b-1)).rootMultiplicity 0+w := by
  obtain ⟨a,e,J,ha,hv,hf⟩ := Cover.face_coordinates h
  have hpos := h.degrees.left_pos
  have hhD : (r+1)*D = r*D+D := Nat.succ_mul r D
  let N := D+d+2*(r*D)+1+(d*(r*B)+(d*((r+1)*B)+v*q))
  have hv' := s.vp'
  obtain ⟨T,W,hw,h0,_,hsrc,hx⟩ :=
    s.expansion hp hr ha hv (e := D+u) (by omega) (N := N) (by unfold N; omega)
  let U := MvPolynomial.C a*reindex (mixed u v) (↑(r*D:ℕ)) 1 P
  let V := MvPolynomial.C e*reindex (mixed u v) (↑((r+1)*D:ℕ)) 1 Q
  have hz (i : ℕ) (hi : i ≤ D+d) : Value U V (r*B) N i (entry W i (r*b-1)) := by
    refine s.select_bounded ha hv rfl rfl hw h0 hsrc hB hb hi (by unfold N; omega) ?_ hc hmass
    have hx := mul_le_mul_of_nonneg_right
      (by omega : (↑(r*D:ℕ):ℤ)+i-↑((r+1)*D:ℕ) ≤ d)
      (Int.natCast_nonneg (r*l))
    apply hx.trans_lt
    exact_mod_cast (show d*(r*l) < r*D by rw [mul_left_comm]; exact Nat.mul_lt_mul_of_pos_left hl hpos)
  obtain ⟨h₁,h₂⟩ := ramified_change a s.first.bound h.leading_left.bound he hu
  obtain ⟨h₃,h₄⟩ := ramified_change e s.second.bound h.leading_right.bound he hu
  have hp' := Nat.mul_pos hpos hB
  have hh : D+d+d*(r*B-1) = d*((r+1)*B)+v*E := by
    rw [add_assoc,show d+d*(r*B-1) = d*(r*B) by
      rw [add_comm,← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel hp'],he]
    ring
  have hi : d*(r*B)+(d*((r+1)*B)+v*q) ≤ N := by unfold N; omega
  have h₅ : X^(D+d) ∣ slice W (r*b-1) := by
    refine X_pow_dvd_iff.mpr fun i hi' => ?_
    rw [slice_coeff]
    refine (hz i hi'.le).below hp' hd hv' hq
      h₁ h₃ h₂ h₄ (by omega) hi ?_ ?_ (first hf)
    · rw [hf.first]; exact hf.monic.pow _
    · rw [hf.first,natDegree_pow,hf.degree]
  have h₆ : (slice W (r*b-1)).coeff (D+d) ≠ 0 := by
    rw [slice_coeff]
    have ht := (hz (D+d) le_rfl).next hp' hd (by decide : 0 < 1) h₁ h₃
      (j := v*E) (M := v*q) (by omega) (by simpa)
    rw [h₂,h₄] at ht
    exact last hf hv' ht
  obtain ⟨h₇,h₈⟩ := hx.ramified_order hv' hn (by unfold N; omega : D+d < N) h₅ h₆
  refine ⟨h₇,Nat.le_of_mul_le_mul_left ?_ hv'⟩
  rw [mul_add]
  omega

theorem third_order {l' r k q : ℕ} (h : Branch P Q H z g r (r+1) M B 3 1 3 2 k)
    (s : PositiveSide P Q L r (r+1) g m b M B u v l D c)
    (hd : 0 < d) (hu : u = v*3+d) (he : D = v*3+d*B)
    (hc : SideVanish K r (r+1) D c l' (D+d)) (hl : d*l < D) (hB : 0 < B) (hb : B < b)
    (hq : 3 ≤ q)
    (first : ∀ {U V : Plane K} {J : K},
      Poles.Face r (r+1) 3 2 B U V (GD.unitLeading (col H)) J →
      ∀ T W, Piece U V T W (r*B) q → ∀ i, i < 3 → entry W i (r*B-1) = 0)
    (last : ∀ {U V : Plane K} {J w : K},
      Poles.Face r (r+1) 3 2 B U V (GD.unitLeading (col H)) J → 0 < v →
      AtIndex (ramify v U) (ramify v V) (r*B) (v*q) (v*3) w → w ≠ 0)
    (hp : Top (axis 1) P (↑(r*b:ℕ))) (hr : Fraction P Q (r*b) A R)
    (hn : A*slice P (r*b) ≠ 0)
    (hmass : ∀ t : K, t ≠ 0 → (col L).rootMultiplicity t ≤ l') :
    slice R (r*b-1) ≠ 0 ∧
      (A*slice P (r*b)).rootMultiplicity 0 ≤ (slice R (r*b-1)).rootMultiplicity 0+3 :=
  sharp_order h s hd hu he hc hl hB hb hq first last hp hr hn hmass

end J2.PositiveSide
