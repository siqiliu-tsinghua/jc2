module

public import J2.ThreeEightyFour.FourGrid
public import J2.Residue.DivFraction
public import J2.Residue.DivideDir
public import J2.Residue.LinearWeight
public import J2.Transfer.Arc
public import J2.Univariate.Change

/-! # The four light centres and their bracket after reversing the grid -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.FourOrbit
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q H U V R : Plane K} {z w a b c d J : K} {f : K[X]} {m i j n p : ℕ}

def reverseGrid (e : ℕ) := reindex (K := K) (dir 3 11) (44*e:ℕ) 1

theorem Table.reverse_monic (h : Table P 3) : MonicY (reverseGrid 3 P) 12 :=
  h.monic.dir_invert h.top (by decide)

theorem Table.grid_coeff (h : Table P 3) (hj : (border (reverseGrid 3 P)).coeff j ≠ 0) :
    j = 3 ∨ j = 6 ∨ j = 9 ∨ j = 12 := by
  rw [border_coeff] at hj
  obtain ⟨n,hn,he⟩ := reindex_hit (MvPolynomial.mem_support_iff.mpr hj)
  have hs := h.side n hn
  have ht := h.top n hn
  rw [wt_dir] at hs ht he
  rw [idx_eq_iff] at he
  omega

theorem Table.grid_third (h : Table P 3) :
    (border (reverseGrid 3 P)).coeff 3 ≠ 0 := by
  rw [border_coeff]
  exact (h.top.dir_entry (i := 11*3) (j := 3) (u := 0) (by decide) (by decide)).trans_ne h.lead

variable [CharZero K]

theorem light (he : f = X^3 * (C a+C b*X+C c*X^2+C d*X^3).comp (X^3))
    (hn : f ≠ 0) (ha : a ≠ 0) (z : K) : f.rootMultiplicity z ≤ 3 := by
  subst f
  let g := C a+C b*X+C c*X^2+C d*X^3
  have hg : g ≠ 0 := fun he => hn (by rw [show C a+C b*X+C c*X^2+C d*X^3 = 0 from he]; simp)
  rw [rootMultiplicity_mul hn]
  by_cases hz : z = 0
  · subst z
    rw [rootMultiplicity_eq_zero (p := g.comp (X^3)) (by simp [g,IsRoot.def,ha]),add_zero]
    exact (order_le_degree _ _).trans (by compute_degree!)
  rw [rootMultiplicity_eq_zero (p := X^3) (by simp [IsRoot.def,hz]),zero_add,
    order_comp_pow hg hz (by decide)]
  apply (order_le_degree _ _).trans
  unfold g
  compute_degree!

theorem Table.light (h : Table P 3) (z : K) :
    (border (reverseGrid 3 P)).rootMultiplicity z ≤ 3 := by
  let f := border (reverseGrid 3 P)
  refine FourOrbit.light (b := f.coeff 6) (c := f.coeff 9) (d := f.coeff 12) ?_
    h.reverse_monic.border_monic.ne_zero h.grid_third z
  change f = _
  ext j
  have he : X^3 * (C (f.coeff 3)+C (f.coeff 6)*X+C (f.coeff 9)*X^2+C (f.coeff 12)*X^3).comp
      (X^3) = C (f.coeff 3)*X^3 + C (f.coeff 6)*X^6 + C (f.coeff 9)*X^9 +
      C (f.coeff 12)*X^12 := by simp only [add_comp,mul_comp,C_comp,pow_comp,X_comp]; ring
  rw [he]
  simp only [coeff_add,coeff_C_mul,coeff_X_pow]
  by_cases hj : j ≤ 12
  · interval_cases j <;> norm_num <;> try exact of_not_not (fun h' => by
      have := h.grid_coeff h'; omega)
  have hf : f.natDegree = 12 := h.reverse_monic.border_degree
  simp [coeff_eq_zero_of_natDegree_lt (show f.natDegree < j by omega),
    show j ≠ 3 by omega,show j ≠ 6 by omega,show j ≠ 9 by omega,show j ≠ 12 by omega]

omit [CharZero K] in
theorem source_eq (hp : Table P 3) (hq : Table Q 4)
    (hj : localJac 12 16 P Q = MvPolynomial.C d*baseForm a b c^3) :
    localJac 96 128 (reverseGrid 3 P) (reverseGrid 4 Q) =
      x K^198*(reindex (dir 3 11) 99 1 ((↑(-3:ℤ):Plane K)*(MvPolynomial.C d*baseForm a b c^3))) := by
  have hy := bound_y K (dir 3 11)
  have hx := bound_x K (dir 3 11)
  have h₁ := (hy.pow 3).C_mul a
  have h₂ := ((hx.pow 6).mul hy).C_mul b
  have h₃ := (hx.pow 9).C_mul c
  have hv : Bound (dir 3 11) (baseForm a b c) 33 :=
    ((h₁.add (h₂.mono (by decide))).add (h₃.mono (by decide))).add (hx.pow 11)
  have hh : Bound (dir 3 11) ((↑(-3:ℤ):Plane K)*(MvPolynomial.C d*baseForm a b c^3)) 99 := by
    rw [← map_intCast (MvPolynomial.C : K →+* Plane K)]
    exact ((hv.pow 3).C_mul d).C_mul _
  have hP : Bound (inward (-11) (-3)) P 132 := hp.top
  have hQ : Bound (inward (-11) (-3)) Q 176 := hq.top
  have he := reindex_inward hP hQ 12 16
  rw [hj] at he
  change localJac 96 128 (reverseGrid 3 P) (reverseGrid 4 Q) =
    reindex (dir 3 11) 297 1 _ at he
  rw [he,hh.reindex_raise (by decide)]
  rfl

omit [CharZero K] in
theorem source (hp : Table P 3) (hq : Table Q 4)
    (hj : localJac 12 16 P Q = MvPolynomial.C d*baseForm a b c^3) :
    x K^198 ∣ localJac 96 128 (reverseGrid 3 P) (reverseGrid 4 Q) :=
  ⟨_,source_eq hp hq hj⟩

variable [IsAlgClosed K]

theorem light_bound (h : Table P 3)
    (hj : x K^198 ∣ localJac 96 128 (reverseGrid 3 P) (reverseGrid 4 Q))
    (hp : 0 < p) (hw : Piece (reverseGrid 3 P^p) (y K^j * reverseGrid 4 Q^p)
      U R (p*12) (i+2*(p*96)+1))
    (hi : i < p*32+32) : entry R i (p*12-1) = 0 := by
  by_contra hn
  obtain ⟨z,k,B,T,hk,_,ho,hW,hb,he⟩ := hw.pole (by omega) (by omega : i < i+2*(p*96)+1) hn
  have hr : DivFraction (reverseGrid 3 P^p) (y K^j * reverseGrid 4 Q^p) (p*96) (p*128) 26 :=
    ⟨_,_,p,96,128,hp,rfl,rfl,rfl,dvd_mul_left _ _,hj⟩
  rw [map_pow,order_pow h.reverse_monic.border_monic.ne_zero] at ho
  have hle : k ≤ p*3 := ho ▸ Nat.mul_le_mul_left _ (h.light z)
  have ht := hW.div_weight hk hb (by omega) he (hr.centered z) (by omega)
  have ht' : ((↑(p*96:ℕ):ℤ)+i-↑(p*128:ℕ))*k < ↑(p*96:ℕ) := by
    apply shrink_weight _ hk hle
    have hh := mul_lt_mul_of_pos_right (show ((↑(p*96:ℕ):ℤ)+i-↑(p*128:ℕ)) < 32 by omega)
      (show 0 < (↑(p*3:ℕ):ℤ) by omega)
    omega
  exact ht'.not_ge ht

/-- The two negative Laurent coefficients needed for each power are read from
the same polynomial remainder. The reverse degree gives the cutoff. -/
theorem tail (h : Table P 3) (g : Table Q 4)
    (hj : localJac 12 16 P Q = MvPolynomial.C d*baseForm a b c^3)
    (hp : 0 < p) (hn : 12*p+11*(j+1) < 3*n+32) :
    ∃ R : Plane K, Low R (p*12) ∧ P^p ∣ y K^j*Q^p-R ∧ entry R n (p*12-1) = 0 := by
  let L : ℤ := ↑j*11+↑p*176
  have hm : MonicY (P^p) (p*12) := h.monic.pow p
  have ht : Bound (dir 3 11) (P^p) (↑(p*12:ℕ)*11) := by
    convert h.top.pow p using 1; omega
  have hu : Bound (dir 3 11) (y K^j*Q^p) L := ((bound_y K _).pow j).mul (g.top.pow p)
  obtain ⟨B,hB⟩ := bound_exists (y K^j*Q^p) (axis 1)
  obtain ⟨A,R,he,hr,ha,hR⟩ := hm.divide_dir (by omega) ht hu hB
  refine ⟨R,hr,⟨A,by rw [he,add_sub_cancel_right]⟩,?_⟩
  by_contra hz
  have hw := hR _ (MvPolynomial.mem_support_iff.mpr hz)
  rw [wt_dir,idx_left,idx_right] at hw
  let i := (L-n*3-↑(p*12-1:ℕ)*11).toNat
  have hi : i < p*32+32 := by unfold i L; unfold L at hw; omega
  have hdiv : (reverseGrid 3 P)^p ∣
      y K^j*reverseGrid 4 Q^p - reindex (dir 3 11) L 1 R := by
    have hh : reindex (dir 3 11) L 1 (y K^j*Q^p) = y K^j * reverseGrid 4 Q^p := by
      rw [show L = ↑j*dir 3 11 1+↑p*↑(44*4:ℕ) by rfl,
        ((bound_y K (dir 3 11)).pow j).reindex_mul (g.top.pow p),g.top.reindex_pow,reindex_ypow]
      rfl
    rw [← hh,he,map_add,add_sub_cancel_right]
    have hb' : reindex (dir 3 11) L 1 (P^p*A) =
        reindex (dir 3 11) (↑(p*12:ℕ)*11) 1 (P^p) * reindex (dir 3 11) (L-↑(p*12:ℕ)*11) 1 A := by
      simpa only [add_sub_cancel,add_sub_cancel_left,add_sub_cancel_right,add_sub_assoc] using ht.reindex_mul ha 1
    rw [hb',show (↑(p*12:ℕ):ℤ)*11 = ↑p*↑(44*3:ℕ) by omega,h.top.reindex_pow]
    exact dvd_mul_right _ _
  have hv := whole (h.reverse_monic.pow p) (reindex_y L hr) hdiv (i+2*(p*96)+1)
  have hzero := light_bound h (source h g hj) hp hv hi
  rw [hR.dir_entry (i := n) (by decide) (by unfold i; omega)] at hzero
  exact hz hzero

end J2.ThreeEightyFour.FourOrbit
