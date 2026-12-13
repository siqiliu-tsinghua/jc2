module

public import J2.TwoSeven.Residues

/-! # The normalized first row and changes of scale of the full table -/

@[expose] public section
noncomputable section
namespace J2.TwoSeven
open Good IsLocalRing MvPolynomial

variable {K : Type*} [Field K] {P Q : Plane K} {s r h J d : K}
    {e : ℕ} {A : ValuationSubring K} {l : List ℕ}

def scale (s r : K) (e : ℕ) (P : Plane K) := J2.dilate s r ((r⁻¹)^(7*e)) P

theorem scale_entry (s r : K) (P : Plane K) (e i j : ℕ) :
    entry (scale s r e P) i j = (r⁻¹)^(7*e)*(s^i*r^j)*entry P i j :=
  entry_dilate ..

theorem Window.scale (g : Window P e h) (s : K) (hr : r ≠ 0) :
    Window (TwoSeven.scale s r e P) e (s*r*h) := by
  constructor
  · intro i j hj
    apply g.support i j
    exact fun he => hj (by rw [scale_entry,he,mul_zero])
  · intro i
    rw [scale_entry,g.lead,pow_add,inv_pow,mul_pow,mul_pow]
    have hx := pow_ne_zero (7*e) hr
    field_simp

theorem Table.scale (g : Table P Q h J d) (s : K) (hr : r ≠ 0) :
    Table (TwoSeven.scale s r 2 P) (TwoSeven.scale s r 3 Q) (s*r*h)
      ((r⁻¹)^14*(r⁻¹)^21*r*J) (d*s^2) := by
  refine ⟨g.hp.scale s hr,g.hq.scale s hr,?_⟩
  rw [TwoSeven.scale,TwoSeven.scale,localJac_dilate_eq,g.source]
  simp only [map_sub,map_one,map_mul,map_pow,subst_C,subst_x,mul_pow]
  ring

def Head (A : ValuationSubring K) (P : Plane K) (e : ℕ) (l : List ℕ) : Prop :=
  ∀ i < l.length, Red A (entry P 0 (7*e-2*i)) (l[i]?.getD 0)

theorem Head.scale (g : Head A P e l) (s : K) : Head A (scale s 1 e P) e l := by
  intro i hi
  simpa [scale_entry] using g i hi

theorem ReadEdge.head (g : ReadEdge A e P s l) (w : Strip P e h) (hr : r ≠ 0)
    (hs : (r⁻¹)^2 = s) (hd : 2*(l.length-1) ≤ 7*e) :
    Head A (scale 1 r e (angular e P)) e l := by
  intro i hi
  have hm : 2*i+(7*e-2*i) = 7*e := by omega
  rw [scale_entry,w.edge_read hm,one_pow,one_mul]
  have he : (r⁻¹)^(7*e)*r^(7*e-2*i) = s^i := by
    rw [← hs,← pow_mul]
    conv_lhs => lhs; rw [← hm,pow_add]
    rw [mul_assoc,inv_pow r (7*e-2*i),inv_mul_cancel₀ (pow_ne_zero _ hr),mul_one]
  rw [he]
  exact g i hi

structure Point (A : ValuationSubring K) (P Q : Plane K) (h J d : K) : Prop
    extends Table P Q h J d where
  left : Head A P 2 headP
  right : Head A Q 3 headQ

theorem Joint.point [IsAlgClosed K] [CharZero K] (g : Joint P Q h J) :
    ∃ (A : ValuationSubring K) (U V : Plane K) (a c : K),
      CharP (ResidueField A) 1009 ∧ Point A U V a c 1 := by
  obtain ⟨A,s,hA,hs,hp,hq⟩ := g.residues
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq s (by decide : 0 < 2)
  have hn : w ≠ 0 := fun he => hs (by rw [← hw,he]; norm_num)
  have hr := inv_ne_zero hn
  have hh := g.table.scale 1 hr
  rw [one_pow,mul_one] at hh
  have he : ((w⁻¹)⁻¹)^2 = s := by rw [inv_inv,hw]
  exact ⟨A,_,_,_,_,hA,hh,hp.head g.left hr he (by decide),hq.head g.right hr he (by decide)⟩

theorem Window.off (g : Window P e h) {i j : ℕ} (he : ¬ Slot e i j) :
    entry P i j = 0 := by_contra fun hn => he (g.support i j hn)

theorem Table.constant (g : Table P Q h J d) :
    J = 2*entry P 0 0*entry Q 0 1 := by
  have hh := congrArg (fun W : Plane K => (border W).eval 0) g.source
  have h₁ : (border Q).coeff 0 = 0 := by
    rw [border_coeff]
    exact g.hq.off (by decide : ¬ Slot 3 0 0)
  rw [border_localJac] at hh
  norm_num [← Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_derivative,h₁] at hh
  rw [entry,entry,← border_coeff,← border_coeff]
  exact hh.symm

theorem Point.constant [CharP (ResidueField A) 1009] (g : Point A P Q h J d) : Red A J 181 := by
  have hp : Red A (entry P 0 0) 40 := by
    simpa [headP] using g.left 7 (by decide)
  have hq : Red A (entry Q 0 1) 141 := by
    simpa [headQ] using g.right 10 (by decide)
  have hc : (1009 : ResidueField A) = 0 := CharP.cast_eq_zero _ 1009
  exact (((Red.lit A 2).mul hp).mul hq).transport g.toTable.constant
    (by linear_combination -11*hc)

theorem Point.scale (g : Point A P Q h J d) (s : K) :
    Point A (TwoSeven.scale s 1 2 P) (TwoSeven.scale s 1 3 Q) (s*h) J (d*s^2) := by
  have hs := g.toTable.scale s one_ne_zero
  simp only [mul_one,inv_one,one_pow,one_mul] at hs
  exact ⟨hs,g.left.scale s,g.right.scale s⟩

end J2.TwoSeven
