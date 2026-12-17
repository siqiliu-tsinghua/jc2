module

public import J2.TwinTwelve.Second
public import J2.Sixfold.Bounds
public import J2.Poles.Leading

/-! # Reading both common expansions and the first residue on the original finite axis -/

@[expose] public section
noncomputable section
namespace J2.TwinTwelve
open Polynomial Residue Cover Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V H : Plane K} {f : K[X]} {a b z J : K}
    {T W : Plane K} {g m : K[X]} {d i j n : ℕ} {p q w c : K}
    {F G : ℕ → Plane K → Plane K → Plane K}

def slide (b : K) := subst (x K) (shiftY 3 (-b))
def alongAxis (b : K) (P : Plane K) := zoom 7 1 (slide b P)
abbrev axisCol (b : K) (P : Plane K) (k : ℕ) := initialCol (slide b P) 7 1 k

omit [CharZero K] [IsAlgClosed K] in
theorem axis_degree (h : alongAxis b P = x K^i*T) (e : First P j g)
    (ho : g.rootMultiplicity 0 = n) (hi : i = j+7*n) : (border T).natDegree = n := by
  obtain ⟨W,rfl,hW⟩ := e.eq
  have hs : Starts (slide b W) n := by
    rw [slide]
    constructor
    · rw [border_shear _ (by decide),hW]
      exact e.ne
    rw [border_shear _ (by decide),hW,← row_order_zero,ho]
  rw [alongAxis,map_mul,map_pow,show slide b (x K) = x K by simp [slide],
    map_mul,map_pow,show zoom 7 1 (x K) = x K by simp [zoom],hi,pow_add,mul_assoc] at h
  have he := mul_left_cancel₀ (pow_ne_zero j (show x K ≠ 0 from MvPolynomial.X_ne_zero _)) h
  have hw := Sixfold.weight (show x K^(7*n) ∣ zoom 7 1 (slide b W) from ⟨T,he⟩)
    (by decide)
  rw [zoom_eq hw] at he
  have ht := mul_left_cancel₀ (pow_ne_zero (7*n) (show x K ≠ 0 from MvPolynomial.X_ne_zero _)) he
  rw [← ht, Nat.cast_mul]
  rw [Nat.cast_mul] at hw
  exact hs.column_degree (by decide) (by decide) hw

omit [CharZero K] [IsAlgClosed K] in
theorem axis_expansion {r s l : ℕ} (e : Expansion r s F)
    (hp : alongAxis b P = x K^(l*r)*U) (hq : alongAxis b Q = x K^(l*s)*V) :
    alongAxis b (F l P Q) = x K^(l*(r*s))*F 0 U V := by
  have h' := e.zoom (show 1*l = l+0 by omega) hp hq
  rw [alongAxis,slide,← e.move]
  exact h'

omit [CharZero K] [IsAlgClosed K] in
theorem Frame.borders (h : Frame P Q f a b J) :
    (axisCol b P 8).natDegree = 8 ∧ (axisCol b Q 12).natDegree = 12 := by
  refine ⟨Starts.column_degree ?_ (by decide : 0 < 7) (by decide : 0 < 1) h.left.low,
    Starts.column_degree ?_ (by decide : 0 < 7) (by decide : 0 < 1) h.right.low⟩
  · constructor <;> rw [slide,border_shear _ (by decide),h.face.first]
    · exact pow_ne_zero _ h.face.monic.ne_zero
    rw [← row_order_zero,order_pow h.face.monic.ne_zero,h.axis]
  constructor <;> rw [slide,border_shear _ (by decide),h.face.second]
  · exact pow_ne_zero _ h.face.monic.ne_zero
  rw [← row_order_zero,order_pow h.face.monic.ne_zero,h.axis]

def output (b : K) (P : Plane K) (k : ℕ) :=
  reindex (inward 7 1) (-(7*(k:ℤ))) 1 (slide b P)

omit [CharZero K] [IsAlgClosed K] in
theorem TwoRows.degrees (t : TwoRows P Q F G U q) (h : Frame P Q f a b J) :
    let A := output b P 8
    let B := output b Q 12
    let D := MvPolynomial.C q*F 0 A B
    (border D).natDegree = 10 ∧ (border (G 0 A D)).natDegree = 35 := by
  let A := output b P 8
  let B := output b Q 12
  let D := MvPolynomial.C q*F 0 A B
  have hp : alongAxis b P = x K^56*A := zoom_eq h.left.low
  have hq : alongAxis b Q = x K^84*B := zoom_eq h.right.low
  have hu : alongAxis b U = x K^70*D := by
    have he := congrArg (fun W => alongAxis b W) t.eq
    change alongAxis _ _ = alongAxis _ _ at he
    have ht := axis_expansion (l := 28) t.base hp hq
    rw [alongAxis,alongAxis,map_mul,map_mul,show slide b (MvPolynomial.C q) =
      MvPolynomial.C q by simp [slide],show zoom 7 1 (MvPolynomial.C q) = MvPolynomial.C q
      by simp [zoom],show zoom 7 1 (slide b (F 28 P Q)) = _ from ht,map_mul,map_pow,
      show slide b (x K) = x K by simp [slide],map_mul,map_pow,
      show zoom 7 1 (x K) = x K by simp [zoom],mul_left_comm] at he
    apply mul_left_cancel₀ (pow_ne_zero 98 (show x K ≠ 0 from MvPolynomial.X_ne_zero _))
    rw [← mul_assoc,← pow_add]
    exact he.symm
  have hn : border U ≠ 0 := fun he => by
    have h₁ := t.order
    rw [he,rootMultiplicity_zero] at h₁
    contradiction
  obtain ⟨_,e,ho⟩ := t.late
  exact ⟨axis_degree hu ⟨hn,U,by simp,rfl⟩ t.order rfl,
    axis_degree (axis_expansion (l := 14) t.next hp hu) e ho rfl⟩

omit [CharZero K] [IsAlgClosed K] in
theorem Frame.remainder (h : Frame P Q f a b J) (hT : (border T).eval 0 ≠ 0)
    (hv : Value P (T*Q) 8 320 35 0) :
    ∃ S R : K[X], R.natDegree ≤ 6 ∧ axisCol b Q 12 = axisCol b P 8*S+R := by
  have ht : Bound (inward 7 1) (slide b (T*Q)) (-(84:ℤ)) := by
    rw [map_mul]
    exact ((nonpos (slide b T) 7 1).mul h.right.low).mono (by decide)
  have hz : axisCol b (T*Q) 12 = C ((border T).eval 0) * axisCol b Q 12 := by
    have he := zoom_eq (m := 84) (a := 7) (b := 1) ht
    have eq := zoom_eq (m := 84) (a := 7) (b := 1) (P := slide b Q) h.right.low
    rw [map_mul (slide b),map_mul,eq,mul_left_comm] at he
    have he' := congrArg border (mul_left_cancel₀
      (pow_ne_zero 84 (show x K ≠ 0 from MvPolynomial.X_ne_zero _)) he)
    rw [map_mul,zoom_border (by decide) (by decide),slide,border_shear _ (by decide)] at he'
    rw [axisCol,map_mul]
    exact he'.symm
  obtain ⟨R,hr,he,S,hs⟩ := (hv.shift (by decide) (by decide : 0 < 3) (-b)).leading (n := 12)
    (by decide) (by decide : 0 < 7) (by decide : 0 < 1) h.left.low ht
    (by decide) (by decide) h.borders.1
  change axisCol b (T*Q) 12 - R = axisCol b P 8*S at hs
  rw [hz] at hs
  let c := (border T).eval 0
  refine ⟨C c⁻¹*S,C c⁻¹*R,?_,?_⟩
  · rw [natDegree_C_mul (inv_ne_zero hT)]
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rcases eq_or_lt_of_le (show 7 ≤ i by omega) with rfl|hl
    · exact he.trans (zero_mul _)
    exact (degree_lt_iff_coeff_zero R 8).mp hr i hl
  rw [mul_left_comm,← mul_add,← sub_eq_iff_eq_add.mp hs,← mul_assoc,← map_mul,
    inv_mul_cancel₀ hT,map_one,one_mul]

end J2.TwinTwelve
