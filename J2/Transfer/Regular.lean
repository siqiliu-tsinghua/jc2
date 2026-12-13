module

public import J2.Transfer.Translated
public import J2.Light.Pair

/-! # Regular height at an outer center of one inherited step -/

@[expose] public section
noncomputable section
namespace J2
open MvPolynomial

variable {K : Type*} [Field K] {P Q : Plane K} {w : Weight}
  {E F A B D L r t c : ℤ} {n : ℕ} {z : K} {f g j : Polynomial K} {s : ℤ} {k l m : ℕ} {J : K}
namespace Arc
open Light Residue

variable [CharZero K] [IsAlgClosed K]

theorem regular (h : Tall P E c f) (hq : Layer 0 1 F Q F g)
    (hj : localJac E F P Q = C J*x K^n) (hJ : J ≠ 0) (hn : (n:ℤ) = E+F-c)
    (hp : Top (dir s 1) P r) (hs : 0 < s)
    (hz : (faceCol (dir s 1) r P).rootMultiplicity z = k)
    (hk : 0 < k) (hl : 0 < l) (he : r-s*E = l*k)
    (hdiv : ∀ j : ℕ, E ∣ c*j → k ∣ j) :
    ∃ p : Polynomial K, p.eval 0 = z ∧
      Deep l (l*k) (subst (x K) (y K+along p) (reindex (dir s 1) r 1 P)) := by
  let W := reindex (dir s 1) r 1 P
  have hW : Starts (center z W) k := by
    rw [← hz]
    let v : Arc K := ⟨s,1,1,y K+C z,z,hs,by decide,by decide,by simp,by simp [y]⟩
    exact v.starts hp
  suffices ∀ {U : Plane K} {i : ℕ}, Starts U k →
      Shifts 1 1 l k (center z W) (center z W) U U →
      (∀ a b : ℕ, 0 < a → 0 < b → Wide (front U k a b) → b*i < a) →
      ∃ p : Polynomial K, p.eval 0 = z ∧ Deep l (l*k) (subst (x K) (y K+along p) W) from
    this (i := 0) hW .refl (by simp; intros; assumption)
  intro U i hu path hv
  induction hd : l-i using Nat.strong_induction_on generalizing U i with
  | h d ih =>
    obtain ⟨a,b,ha,hb,hle,hw,hr⟩ := slope hu hk (Nat.mul_pos hl hk)
    obtain ⟨p,hp0,hp'⟩ := Light.arc path
    rcases hle.eq_or_lt with heq|hlt
    · refine ⟨p,hp0,?_⟩
      rw [← hp']
      have he' : a = b*l := Nat.eq_of_mul_eq_mul_right hk (by rwa [mul_assoc])
      have hw' := weaken (u := l) (v := 1) hw hb (by rw [one_mul,mul_comm,he'])
      rw [Nat.cast_one,← Nat.cast_mul] at hw'
      exact hw'
    obtain ⟨hco,hwide⟩ := hr hlt
    have ht : Split U U (front U k a b) 1 1 k a b := by
      refine ⟨hwide.ne,homogeneous_face _ _ _,hwide,hu.front_height ha b,1,1,
        one_ne_zero,one_ne_zero,?_⟩
      simp
    let v : Arc K := ⟨s,a,b,y K+along p,z,hs,by exact_mod_cast ha,by exact_mod_cast hb,
      by simp [border_along,hp0],by simp [along_dy,y]⟩
    have he' : U = v.chart r P := hp'
    have hv' := focus (v := v) hp (show v.s*E < r by
      change s*E < r
      have : 0 < (l:ℤ)*k := by positivity
      omega)
      hk hz (show Bound v.inner (v.chart r P) (-(v.a*k)) by rw [← he']; exact hw) (by
        change 0 < (b:ℤ)*(r-s*E)-a*k
        rw [he,sub_pos]; exact_mod_cast hlt)
    have hd' := ht.degree hb
    have hne : col (front U k a b) ≠ 0 := fun hh => by rw [hh,Polynomial.natDegree_zero] at hd'; omega
    obtain ⟨w,hroot⟩ := IsAlgClosed.exists_root (col (front U k a b)) (by
      rw [Polynomial.degree_eq_natDegree hne,hd']; simp [hk.ne'])
    have hval : E ∣ c*((col (front U k a b)).rootMultiplicity w:ℤ) := by
      rw [he']; exact hv'.orders h hq hJ hn hj w
    have hfull := le_antisymm ((order_le_degree _ w).trans_eq hd')
      (Nat.le_of_dvd ((Polynomial.rootMultiplicity_pos hne).mpr hroot) (hdiv _ hval))
    obtain rfl := ht.integer hb hco hk hfull
    rw [one_mul] at hlt
    have ha' := Nat.lt_of_mul_lt_mul_right hlt
    have tt : Tie U U 1 1 k a 1 :=
      ⟨ha,hb,hco,by simpa only [one_mul] using hw,by simpa only [one_mul] using hw,
        Or.inl (by simpa only [one_mul] using hwide)⟩
    have hw' := hu.shift (show border (shiftY a w) = Polynomial.X by simp [shiftY,ha.ne'])
    have h₁ := hv a 1 ha hb hwide
    refine ih (l-a) (by omega) hw' (path.push tt ha' ht hfull) (i := a) ?_ rfl
    intro a' b' ha'' hb'' hh'
    obtain ⟨hb',hh⟩ := shiftY_front hw w
    exact hh'.after ha'' hb'' hb' (hh.symm ▸ ht.translate hfull)

omit [IsAlgClosed K] in
theorem counterpart_at (hp : Starts P k) (hk : 0 < k) (he : E = l*k) (hl : 0 < l)
    (hj : localJac E F P Q = C J*x K^n) (hn : E+F ≤ (n:ℤ)+l) (hJ : J ≠ 0)
    (hb : Deep l (l*k) P) : Bound (inward l 1) Q (-F) := by
  have hq : Q ≠ 0 := by
    intro hq
    simp only [hq,localJac,radial,map_zero,mul_zero,sub_zero] at hj
    exact mul_ne_zero (C_ne_zero.mpr hJ) (pow_ne_zero _ (X_ne_zero _)) hj.symm
  obtain ⟨B,q,hQ⟩ := layer_exists l 1 F hq
  have hB : B ≤ 0 := by
    by_contra! hpos
    have hu : Bound (inward l (↑(1:ℕ))) P (-((l:ℤ)*k)) := by
      rw [Nat.cast_one,← Nat.cast_mul]; exact hb
    let p := border (reindex (inward l (↑(1:ℕ))) (-((l:ℤ)*k)) 1 P)
    have hh : Layer l 1 E P 0 p := by
      constructor <;> rw [show 0-1*E = -((l:ℤ)*k) by rw [he,one_mul,zero_sub]]
      · exact hp.top hu
      · exact (hu.border_reindex 1).symm
    have hd : p.natDegree = k := hp.column_degree hl (by decide) hu
    have hrel : RowRel 0 B p q := by
      have hx := hh.bracket hQ
      have hw := ((bound_x K (inward l 1)).pow n).C_mul J
      rw [hj,hw.face_zero (by rw [inward_zero]; omega),map_zero,mul_zero,sub_eq_zero] at hx
      exact hx
    unfold RowRel at hrel
    rw [Int.cast_zero,zero_mul,zero_mul,eq_comm,mul_eq_zero] at hrel
    exact hrel.elim (mul_ne_zero (Int.cast_ne_zero.mpr hpos.ne') (hQ.ne (by decide)))
      (mt Polynomial.derivative_eq_zero.mp (by rw [hd]; omega))
  exact hQ.top.bound.mono (by omega)

omit [IsAlgClosed K] in
theorem counterpart (hp : Starts P k) (hk : 0 < k) (he : E = l*k) (hl : 0 < l)
    (hj : localJac E F P Q = C J*x K^n) (hn : E+F ≤ (n:ℤ)) (hJ : J ≠ 0)
    (hb : Deep l (l*k) P) : Bound (inward l 1) Q (-F) :=
  counterpart_at hp hk he hl hj (by omega) hJ hb

end Arc
end J2
