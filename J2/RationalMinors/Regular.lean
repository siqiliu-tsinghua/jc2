module

public import J2.RationalMinors.Shift
public import J2.Residue.Common

/-! # Equality in the two smallest principal minors forces full integral depth -/

@[expose] public section
noncomputable section
namespace J2.RationalMinors
open Polynomial Residue Minors

variable {K : Type*} [Field K] {P Q B R S T U V : Plane K}
    {f g p q A D : K[X]} {a b e r s t u v : ℤ} {i j h k m n l d E F N : ℕ}
    {I J : Fin h → ℕ} {M L : ℕ → K[X]}
variable [CharZero K] [IsAlgClosed K]

omit [CharZero K] [IsAlgClosed K] in
theorem full (hm : 0 < k) (hk : k ≤ m) (hh : 1 ≤ h) (hh' : h ≤ 2) (ho : Odd l)
    (hd : m ∣ h*k) (hf : m ∣ l*k) : k = m := by
  suffices m ∣ k from hk.antisymm (Nat.le_of_dvd hm this)
  interval_cases h
  · simpa using hd
  obtain ⟨u,rfl⟩ := ho
  rw [add_mul,one_mul,mul_right_comm] at hf
  exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hd u)).mp hf

/-- Equality for the first or second principal determinant, with an odd
partner multiplicity, prevents every split before depth d. -/
theorem regular {J : K} {c : ℤ} (ht : Table P Q B m N 1 M)
    (hm : 0 < m) (hh : 1 ≤ h) (hh' : h ≤ 2) (ho : Odd l)
    (hp : border B = X^m) (hq : Starts Q l) (hd : 0 < d)
    (hE : E = d*m) (hF : F = d*l) (hn : E+F < n+d)
    (hj : localJac E F P Q = MvPolynomial.C J*x K^n) (hJ : J ≠ 0)
    (hc : c*m ≤ E) (hn' : ((E:ℤ)+F-c).toNat = n) (hi : i+(h+2*1+1)*E < N)
    (ha : (principal M h).det.coeff i ≠ 0)
    (he : ((h:ℤ)*E+i-h*F)*m ≤ (h:ℤ)*h*E) : RegularAt P m d := by
  have h₀ : 0 < E := hE.symm ▸ Nat.mul_pos hd hm
  suffices ∀ k : ℕ, (∀ a b : ℕ, 0 < a → 0 < b → Wide (front P m a b) → b*k < a) →
      RegularAt P m d from this 0 (by simp; intros; assumption)
  intro k hv
  induction hu : E-k using Nat.strong_induction_on generalizing P Q B M k with
  | h u ih =>
    obtain ⟨R,hr,_⟩ := ht 0 (by decide)
    have hs := hr.starts hm hp (by omega)
    obtain ⟨a,b,ha',hb,hl,hw,hv'⟩ := slope hs hm h₀
    rcases hl.eq_or_lt with hdl|hlt
    · have hd' := weaken (u := d) (v := 1) hw hb (by
        rw [one_mul]
        apply le_of_mul_le_mul_right _ hm
        rw [hdl,mul_comm d b,mul_assoc,← hE])
      rw [Nat.cast_one,← Nat.cast_mul] at hd'
      exact ⟨0,_,by simpa [zoom] using (zoom_eq (a := d) (b := 1) hd')⟩
    obtain ⟨hco,hwide⟩ := hv' hlt
    have hs' : Split P P (front P m a b) 1 1 m a b :=
      ⟨hwide.ne,homogeneous_face _ _ _,hwide,hs.front_height ha' b,1,1,
        one_ne_zero,one_ne_zero,by simp⟩
    have hs₀ : Source P Q E F c := ⟨J,by rw [hn']; exact hj⟩
    have hz' := ht.allocation_at hm hp (MomentOrder.ratio_of_source hs₀) hc hi
      (I := (Fin.val : Fin h → ℕ)) (J := Fin.val) (fun r => by omega) (fun r => by omega)
      ha he ha' hb hlt hw
    have hr' := MomentLimit.joint_front_at hs hq hm hE hF hn
      (hj.trans (mul_comm ..)) (by simpa using hJ) ha' hb hlt hw
    have hdeg := hs'.degree hb
    have hne : col (front P m a b) ≠ 0 := fun h => by rw [h,natDegree_zero] at hdeg; omega
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_root (col (front P m a b)) (by
      rw [Polynomial.degree_eq_natDegree hne,hdeg]; simp [hm.ne'])
    have hu := full ((rootMultiplicity_pos hne).mpr hz)
      ((order_le_degree _ _).trans_eq hdeg) hh hh' ho (hz' z) ⟨_,hr'.2 z⟩
    obtain rfl := hs'.integer hb hco hm hu
    rw [one_mul] at hlt
    have hc' := hv a 1 ha' hb hwide
    rw [one_mul] at hc'
    have ha'' := (Nat.le_mul_of_pos_right a hm).trans_lt hlt
    let U := subst (x K) (shiftY a z)
    have hG : translateY (C z*X^a) = U := by simp [U,translateY,shiftY]
    obtain ⟨L,t',he'⟩ := shift ht hm (C z*X^a)
    rw [hG] at t'
    have ht' : border (shiftY a z) = X := by simp [shiftY,ha'.ne']
    have hb' : border (U B) = X^m := by simp [U,border_subst,ht',hp]
    have hj' : localJac E F (U P) (U Q) = MvPolynomial.C J*x K^n := by
      rw [show U = subst (x K) (shiftY a z) from rfl,localJac_subst_y,hj]
      simp [shiftY,y]
    have hw' : ∀ a' b' : ℕ, 0 < a' → 0 < b' → Wide (front (U P) m a' b') → b'*a < a' := by
      intro a' b' h₁ h₂ hw''
      obtain ⟨hb₀,hh₀⟩ := shiftY_front hw z
      exact hw''.after h₁ h₂ hb₀ (hh₀.symm ▸ hs'.translate hu)
    obtain ⟨p,hp'⟩ := ih (E-a) (by omega) t' hb' (hq.shift ht') hj'
      (by rw [he' h hh hh']; exact ha) a hw' rfl
    refine ⟨p+C z*X^a,?_⟩
    simpa only [U,subst_subst,subst_x,shiftY,map_add,subst_y,subst_C,map_mul,map_pow,
      along_C,along_X,add_assoc] using hp'

end J2.RationalMinors
