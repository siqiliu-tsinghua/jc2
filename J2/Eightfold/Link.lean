module

public import J2.TwoSixteen.Third
public import J2.Residue.Ceiling
public import J2.Path.SideValues

/-! # Propagating the eightfold third-order pole through one ramified side -/

@[expose] public section
noncomputable section
namespace J2.Eightfold
open Polynomial Residue

variable {K : Type*} [Field K] {P Q H L R : Plane K} {z : K} {A : Polynomial K}
    {M B g m b u v l D c d n : ℕ}

private theorem ramified_change (a : K)
    (hs : Bound (mixed u v) P (↑(n*D:ℕ)))
    (hw : Bound (mixed ↑(3:ℕ) ↑(1:ℕ)) P (↑(n*3:ℕ)))
    (he : D = v*3+d*B) (hg : u = v*3+d) :
    let U := MvPolynomial.C a*reindex (mixed u v) (↑(n*D:ℕ)) 1 P
    Bound (inward d ↑(1:ℕ)) U (-((d:ℤ)*↑(n*B:ℕ))) ∧
    reindex (inward d ↑(1:ℕ)) (-((d:ℤ)*↑(n*B:ℕ))) 1 U =
      ramify v (MvPolynomial.C a*reindex (mixed ↑(3:ℕ) ↑(1:ℕ)) (↑(n*3:ℕ)) 1 P) := by
  obtain ⟨h₁,h₂⟩ := hs.ramified_gap (w := 3) (d := d) (m := n*B) hw
    (by rw [he]; ring) hg
  refine ⟨h₁.C_mul _,?_⟩
  rw [reindex_C_mul,map_mul,ramify_C]
  exact congrArg (MvPolynomial.C a * ·) h₂

variable [CharZero K] [IsAlgClosed K]

theorem link_bounded {l' : ℕ} (h : Branch P Q H z g 2 3 M B 3 1 3 2 8)
    (s : PositiveSide P Q L 2 3 g m b M B u v l D c)
    (hd : 0 < d) (hu : u = v*3+d) (he : D = v*3+d*B)
    (hc : SideVanish K 2 3 D c l' (D+d)) (hl : d*l < D) (hB : 0 < B) (hb : B < b)
    (hm : Mark B (GD.unitLeading (col H)) (z^3))
    (hp : Top (axis 1) P (↑(2*b:ℕ))) (hr : Fraction P Q (2*b) A R)
    (hn : A*slice P (2*b) ≠ 0)
    (hmass : ∀ t : K, t ≠ 0 → (col L).rootMultiplicity t ≤ l') :
    TwoSixteen.Third (slice R (2*b-1)) (A*slice P (2*b)) := by
  obtain ⟨a,e,J,ha,hv,hf⟩ := Cover.face_coordinates h
  let N := D+d+2*(2*D)+1+(d*(2*B)+(d*(3*B)+v*30))
  have hv' := s.vp'
  obtain ⟨T,W,hw,h0,_,hsrc,hx⟩ :=
    s.expansion hp hr ha hv (e := D+u) (by omega) (N := N) (by unfold N; omega)
  let U := MvPolynomial.C a*reindex (mixed u v) (↑(2*D:ℕ)) 1 P
  let V := MvPolynomial.C e*reindex (mixed u v) (↑(3*D:ℕ)) 1 Q
  have hz (i : ℕ) (hi : i ≤ D+d) : Value U V (2*B) N i (entry W i (2*b-1)) := by
    refine s.select_bounded ha hv rfl rfl hw h0 hsrc hB hb hi (by unfold N; omega) ?_ hc hmass
    have hx := mul_le_mul_of_nonneg_right
      (by omega : (↑(2*D:ℕ):ℤ)+i-↑(3*D:ℕ) ≤ d)
      (Int.natCast_nonneg (2*l))
    apply hx.trans_lt
    exact_mod_cast (show d*(2*l) < 2*D by rw [mul_left_comm]; omega)
  obtain ⟨h₁,h₂⟩ := ramified_change a s.first.bound h.leading_left.bound he hu
  obtain ⟨h₃,h₄⟩ := ramified_change e s.second.bound h.leading_right.bound he hu
  have hp' : 0 < 2*B := by omega
  have hh : D+d+d*(2*B-1) = d*(3*B)+v*3 := by
    rw [add_assoc,show d+d*(2*B-1) = d*(2*B) by
      rw [add_comm,← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel hp'],he]
    ring
  have hi : d*(2*B)+(d*(3*B)+v*30) ≤ N := by unfold N; omega
  have h₅ : X^(D+d) ∣ slice W (2*b-1) := by
    refine X_pow_dvd_iff.mpr fun i hi' => ?_
    rw [slice_coeff]
    refine (hz i hi'.le).below hp' hd hv' (by decide : 3 ≤ 30)
      h₁ h₃ h₂ h₄ (by omega) hi ?_ ?_ (fun _ _ hw j hj => earlier hf hm hw hj)
    · rw [hf.first]; exact hf.monic.pow _
    · rw [hf.first,natDegree_pow,hf.degree]
  have h₆ : (slice W (2*b-1)).coeff (D+d) ≠ 0 := by
    rw [slice_coeff]
    have ht := (hz (D+d) le_rfl).next hp' hd (by decide : 0 < 1) h₁ h₃
      (j := v*3) (M := v*30) (by omega) (by simpa)
    rw [h₂,h₄] at ht
    exact ramified_third hf hm hv' ht
  obtain ⟨h₇,h₈⟩ := hx.ramified_order hv' hn (by unfold N; omega : D+d < N) h₅ h₆
  refine ⟨h₇,Nat.le_of_mul_le_mul_left ?_ hv'⟩
  rw [mul_add]
  omega

theorem link (h : Branch P Q H z g 2 3 M B 3 1 3 2 8)
    (s : PositiveSide P Q L 2 3 g m b M B u v l D c)
    (hd : 0 < d) (hu : u = v*3+d) (he : D = v*3+d*B)
    (hc : SideVanish K 2 3 D c l (D+d)) (hl : d*l < D) (hB : 0 < B) (hb : B < b)
    (hm : Mark B (GD.unitLeading (col H)) (z^3))
    (hp : Top (axis 1) P (↑(2*b:ℕ))) (hr : Fraction P Q (2*b) A R)
    (hn : A*slice P (2*b) ≠ 0) :
    TwoSixteen.Third (slice R (2*b-1)) (A*slice P (2*b)) :=
  link_bounded h s hd hu he hc hl hB hb hm hp hr hn (fun _ => s.col_order_le)

theorem exclude_link {q : ℕ} (h : Branch P Q H z g 2 3 M B 3 1 3 2 8)
    (s : PositiveSide P Q L 2 3 g m b M B u v l D c)
    (t : Centered P Q 2 3 m b q)
    (hd : 0 < d) (hu : u = v*3+d) (he : D = v*3+d*B)
    (hc : c*l ≤ D) (hl : d*l < D) (hB : 0 < B) (hb : B < b)
    (hq : m ≤ q+b) (hw : 3*b < m)
    (hm : Mark B (GD.unitLeading (col H)) (z^3)) : False := by
  obtain ⟨T,hT⟩ := t.toNormal.horizontal_data
  have hp : Top (axis 1) P (↑(2*b:ℕ)) := hT.minimal.horizontal hT.left
  have hs : Top (axis 1) Q (↑(3*b:ℕ)) := hT.minimal.horizontal_right hT.right
  obtain ⟨n,R,hr⟩ := fraction hp.bound (by omega) hs.bound
  have hne := hT.top_orders.1
  have ha := pow_ne_zero n hne
  obtain ⟨hn,hord⟩ := link h s hd hu he (SideVanish.light hc) hl hB hb hm hp hr (mul_ne_zero ha hne)
  exact hT.single_strict (hT.only_center t hq) hr ha hn hord (by decide) hw

end J2.Eightfold
