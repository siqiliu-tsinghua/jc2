module

public import J2.Cover.Original
public import J2.Cover.Orbit
public import J2.Local.Grid
public import J2.Poles.Unit

/-! # Keeping the original low centre and cyclic grid down to slope one -/

@[expose] public section
noncomputable section
namespace J2.IntegralAxis
open MvPolynomial Poles Residue

variable {K : Type*} [Field K] {P Q R : Plane K} {f g : Polynomial K} {J z : K}
    {u p m n E F l r s c γ : ℕ}

/-- A centre of order at least two in the covering variable, with the
    original lower bound after centring. -/
def Arc (u E : ℕ) (P : Plane K) : Prop :=
  ∃ T : Polynomial K, Bound (inward u 1)
    (subst (x K) (y K+x K^2*along T) P) (-(E:ℤ))

theorem Arc.initial (h : Bound (inward u 1) P (-(E:ℤ))) : Arc u E P :=
  ⟨0,by simpa using h⟩

theorem Arc.shift (h : Arc u E P) (hl : 1 < l) (z : K) :
    Arc u E (subst (x K) (shiftY l z) P) := by
  obtain ⟨T,hT⟩ := h
  refine ⟨T - Polynomial.C z*Polynomial.X^(l-2),?_⟩
  rw [subst_subst,shiftY,map_add,map_mul,map_pow,subst_y,subst_x,subst_C]
  rw [map_sub,map_mul,map_pow,along_X,along_C,
    show y K+x K^2*(along T-C z*x K^(l-2))+C z*x K^l = y K+x K^2*along T by
      have he : x K^2*x K^(l-2) = x K^l := by rw [← pow_add,show 2+(l-2)=l by omega]
      linear_combination -C z*he]
  exact hT

theorem grid_mod {q : ℕ} (h : Bound (mixed u p) P E) (he : p ∣ u+q) (a : K) :
    Grid (C a*reindex (mixed u p) E 1 P) q p E := by
  rw [← zero_add (E:ℤ)]
  apply (grid_C a _ _).mul
  rw [zero_add]
  intro m hm
  obtain ⟨d,hd,rfl⟩ := reindex_hit hm
  rw [idx_left,idx_right,Int.toNat_of_nonneg (sub_nonneg.mpr (h _ hd)),wt_mixed]
  have ht : (p:ℤ) ∣ u+(q:ℤ) := by exact_mod_cast he
  convert dvd_sub (dvd_mul_right (p:ℤ) (d 0:ℤ)) (dvd_mul_of_dvd_left ht (d 1:ℤ)) using 1
  ring

theorem aligned_mod {q : ℕ} {t : ℤ} [CharZero K] (h : Grid P q p t)
    (hr : PureRow (dir 1 l) P m z) (hz : z ≠ 0) (hm : 0 < m)
    (hdm : (p:ℤ) ∣ q*(m:ℤ)+t) :
    p ∣ l+q := by
  obtain ⟨b,hb,he⟩ := hr
  have hh := coeff_second_power hz hm hb
  rw [← he,faceCol] at hh
  obtain ⟨d,ht,hy⟩ := profile_hit (i := 1) hh
  obtain ⟨hd,hw⟩ := mem_face_iff.mp ht
  rw [wt_dir,dir_one,hy,Nat.cast_sub hm,Nat.cast_one,mul_one,sub_mul,one_mul] at hw
  have h₁ := h _ hd
  rw [hy,Nat.cast_sub hm,Nat.cast_one] at h₁
  have h₂ : (p:ℤ) ∣ (l:ℤ)+(q:ℤ) := by
    convert dvd_add h₁ hdm using 1
    linear_combination -hw
  exact_mod_cast h₂

theorem grid (h : Bound (mixed u p) P E) (he : p ∣ u+(p-1)) (a : K) :
    Grid (C a*reindex (mixed u p) E 1 P) (p-1) p E :=
  grid_mod h he a

theorem aligned [CharZero K] (h : Grid P (p-1) p m)
    (hr : PureRow (dir 1 l) P m z) (hz : z ≠ 0) (hm : 0 < m) (hp : 0 < p) :
    p ∣ l+(p-1) :=
  aligned_mod h hr hz hm (by
    rw [Nat.cast_sub hp,Nat.cast_one,sub_mul,one_mul,sub_add_cancel]
    exact dvd_mul_right _ _)

structure Side (u p m : ℕ) (P : Plane K) : Prop where
  grid : Grid P (p-1) p m
  arc : Arc u m P

theorem Side.shift (h : Side u p m P) (hl : 1 < l) (hz : z ≠ 0 → p ∣ l+(p-1)) :
    Side u p m (subst (x K) (shiftY l z) P) := by
  by_cases ha : z = 0
  · simpa [ha,shiftY] using h
  exact ⟨h.grid.shift (hz ha) z,h.arc.shift hl z⟩

variable [CharZero K] [IsAlgClosed K]

theorem lower (H : Upper m n 1 c P Q f g J) (hp : 0 < p)
    (ha : Side u p m P) (hb : Side u p n Q)
    (hl : 1 ≤ l) (h : Level (dir 1 l) P m) :
    ∃ U V, Upper m n 1 c U V f g J ∧ Side u p m U ∧ Side u p n V ∧
      Level (dir 1 1) U m ∧ Level (dir 1 1) V n := by
  induction l,hl using Nat.le_induction generalizing P Q with
  | base =>
    refine ⟨_,_,H,ha,hb,h,H.outer.1.bound_at H.mp H.lp H.vertex ?_ h⟩
    exact fun hz => H.gn (by rw [← H.second,hz,map_zero])
  | succ k hk ih =>
    obtain ⟨a,h₁⟩ := H.pure (by simp) (by rw [dir_zero,dir_one]; omega) h
    obtain ⟨h₂,h₃⟩ := h₁.translate h (by simp) (n := k+1) (by simp)
    have hm := fun hn => aligned ha.grid h₁ hn H.mp hp
    have gs := H.shift (by omega : 0 < k+1) a
    refine ih gs (ha.shift (by omega) hm) (hb.shift (by omega) hm)
      (advance h₂ h₃ H.mp (by simp) rfl (by simp) ?_)
    intro a b h₄ h₅ h₆
    apply gs.pure _ _ h₆
    · simp [blend]; omega
    · simp only [blend,dir_zero,dir_one,Nat.cast_one,Nat.cast_add]
      have hk' : (1:ℤ) ≤ k := by omega
      nlinarith

omit [CharZero K] [IsAlgClosed K] in
theorem upper (h : Face r s m c m P Q f J) (hc : 1 < c)
    (ht : 0 < f.rootMultiplicity 0) (hz : f.rootMultiplicity 0 < m)
    (hm : Nat.Coprime m c) :
    Upper (r*m) (s*m) 1 c P Q (f^r) (f^s) J := by
  have hr := h.left
  have h₁ : 0 < r := by omega
  have hn := h.monic.ne_zero
  have hd : (f^r).natDegree = r*m := by rw [Polynomial.natDegree_pow,h.degree]
  have he : (r*m+s*m)*1 = (r+s)*m := by rw [mul_one,add_mul]
  refine ⟨h.first,h.second,pow_ne_zero _ hn,pow_ne_zero _ hn,Nat.mul_pos h₁ h.dp,
    by decide,hd,?_,hc,by rw [he]; exact h.bound,?_,h.jn,?_⟩
  · intro z hh
    rw [hd,order_pow hn] at hh
    have hz' := Nat.mul_left_cancel h₁ hh
    obtain ⟨a,ha,ha'⟩ := full_multiplicity hn h.degree hz'
    have hh' := (Polynomial.rootMultiplicity_pos hn).mp ht
    have hnz : z ≠ 0 := fun e => by rw [e] at hz'; omega
    simp [Polynomial.IsRoot,ha',ha,hnz] at hh'
  · intro i ha hb
    simp only [mul_one] at ha hb
    have ha' : r*m ∣ s*m*i := by exact_mod_cast ha
    have hb' : r*m ∣ c*i := by exact_mod_cast hb
    rw [mul_right_comm] at ha'
    obtain ⟨v,rfl⟩ := h.coprime.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_right h.dp ha')
    rw [mul_left_comm] at hb'
    exact Nat.mul_dvd_mul_left r (hm.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left h₁ hb'))
  · rw [he,mul_one,mul_one]; exact h.equation

structure UnitFace (r s m c p : ℕ) (P Q : Plane K) (f : Polynomial K) (J : K) : Prop extends
    Face r s m c m P Q f J where
  a : Side m p (r*m) P
  b : Side m p (s*m) Q
  low : Level (dir 1 1) P (r*m)
  high : Level (dir 1 1) Q (s*m)

theorem unit {H : Plane K} {M k d : ℕ} (h : Branch P Q H z d r s M m m p m c k)
    (hγ : γ = m+p) (he : m+p*d = m*γ) (hc : 1 < c)
    (hm : Nat.Coprime m c) (hg : p ∣ m+(p-1)) :
    ∃ U V J, UnitFace r s m c p U V (GD.unitLeading (col H)) J := by
  obtain ⟨a,b,J,_,_,hu⟩ := Cover.face_coordinates h
  have hp := h.edge.pos
  obtain ⟨ht,hz⟩ := Cover.positive_zero h
  have hz' : (GD.unitLeading (col H)).rootMultiplicity 0 < m := by
    exact lt_of_lt_of_le (by simpa using Nat.mul_lt_mul_of_pos_right hc ht) hz
  have hl := (Cover.level hγ he h.degrees.left h.leading_left.bound).C_mul a
  obtain ⟨U,V,hv,h₁,h₂,hl,hh⟩ := lower (upper hu hc ht hz' hm) hp
    ⟨grid h.leading_left.bound hg a,Arc.initial (Cover.original_bound h.leading_left.bound a)⟩
    ⟨grid h.leading_right.bound hg b,Arc.initial (Cover.original_bound h.leading_right.bound b)⟩
    (by omega) hl
  refine ⟨U,V,J,⟨hu.left,hu.right,hu.coprime,hu.dp,hu.bound,hu.monic,hu.degree,hu.clock,hv.first,
    hv.second,hu.jn,?_⟩,h₁,h₂,hl,hh⟩
  simpa only [mul_one,add_mul] using hv.equation

end J2.IntegralAxis
