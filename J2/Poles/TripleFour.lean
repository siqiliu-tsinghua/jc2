module

public import J2.Poles.ThreeHalves
public import J2.Crossing.Primitive

/-! # The two possible exterior splits at triple height and area exponent four -/

@[expose] public section
noncomputable section
namespace J2.Poles
open Polynomial

variable {K : Type*} [Field K] {P Q : Plane K} {w : Weight} {E F m n a b k : ℕ}
    {A d : ℤ} {J : K}

theorem reduced_gaps (hc : a.Coprime b) (hd : 0 < d) (hx : w 0 = d*b)
    (hy : w 1 = d*a) : Gaps b (faceCol w A P) := by
  intro i j hi hj hij
  obtain ⟨p,hp,he⟩ := profile_hit (i := 1) hi
  obtain ⟨t,ht,ht'⟩ := profile_hit (i := 1) hj
  have h₁ := (mem_face_iff.mp hp).2
  have h₂ := (mem_face_iff.mp ht).2
  rw [wt_pair,he,hx,hy] at h₁
  rw [wt_pair,ht',hx,hy] at h₂
  have h₃ : b ∣ a*(j-i) := by
    rw [← Int.natCast_dvd_natCast,Nat.cast_mul,Nat.cast_sub hij.le]
    refine ⟨(p 0:ℤ)-t 0,mul_left_cancel₀ hd.ne' ?_⟩
    linear_combination h₂-h₁
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hij) (hc.symm.dvd_of_dvd_mul_left h₃)
  omega

private theorem allowed_four (ha : 0 < a) (hb : 0 < b) (hl : b < 3*a)
    (hu : a < 4*b) (hk : 0 < k) (hm : k < 3) (hs : b+k ≤ 3 ∨ b*k ≤ 3)
    (hd : 3*a-b ∣ (4*b-a)*k) :
    (a = 1 ∧ b = 1 ∧ k = 2) ∨ (a = 1 ∧ b = 2 ∧ k = 1) := by
  have hw : b ≤ 3 := by have := Nat.le_mul_of_pos_right b hk; omega
  have ht : ∀ a : Fin 12, ∀ b : Fin 4, ∀ k : Fin 3, 0 < a.val → 0 < b.val →
      b.val < 3*a.val → a.val < 4*b.val → 0 < k.val →
      (b.val+k.val ≤ 3 ∨ b.val*k.val ≤ 3) →
      3*a.val-b.val ∣ (4*b.val-a.val)*k.val →
      (a.val = 1 ∧ b.val = 1 ∧ k.val = 2) ∨ (a.val = 1 ∧ b.val = 2 ∧ k.val = 1) := by
    decide +kernel
  exact ht ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨k,hm⟩ ha hb hl hu hk hs hd

variable [CharZero K] [IsAlgClosed K]

/-- Reduce a proper exterior split to the primitive weights (b,a) and
the integral pole mass k in units of the radial degree E. The last
implication distinguishes a nonzero pole from one at the origin. -/
theorem OuterOrders.reduced_pole {W c : ℕ} (h : OuterOrders P m E) (hm : m = W*E)
    (hj : localJac E F P Q = MvPolynomial.C J*x K^n) (hn : J ≠ 0)
    (hc : n+c = E+F) (hpos : E < c*m) (hx : 0 < w 0) (hy : 0 < w 1)
    (hw : w 0 < W*w 1) (hp : Level w P m) (hh : ¬ ∃ z : K, PureRow w P m z) :
    ∃ (a b k : ℕ) (d : ℤ) (z : K), 0 < a ∧ 0 < b ∧ 0 < d ∧ a.Coprime b ∧
      w 1 = d*a ∧ w 0 = d*b ∧ b < W*a ∧ a < c*b ∧ 0 < k ∧ k < W ∧
      (b+k ≤ W ∨ b*k ≤ W) ∧ W*a-b ∣ (c*b-a)*k ∧
      (faceCol w (m*w 1) P).rootMultiplicity z = E*k ∧ (z ≠ 0 → b*k ≤ W) := by
  have he := h.ep
  have hm' : 0 < m := Nat.pos_of_mul_pos_left (by omega : 0 < c*m)
  have hd : w 0*E < m*w 1 := by
    rw [hm,Nat.cast_mul,mul_right_comm]
    exact mul_lt_mul_of_pos_right hw (Nat.cast_pos.mpr he)
  obtain ⟨hu,z,hz,hdiv⟩ := outer_pole hj hn hc h.vertex hm' hpos hx hy hd hp hh
  obtain ⟨a,b,d,ha,hb,hd',hco,h₁,h₂⟩ := reduce_pair hy hx
  have hl : b < W*a := by
    rw [h₁,h₂,← mul_assoc,mul_comm (W:ℤ),mul_assoc] at hw
    exact_mod_cast lt_of_mul_lt_mul_left hw hd'.le
  have hu' : a < c*b := by
    rw [h₁,h₂,mul_assoc,mul_comm (b:ℤ)] at hu
    exact_mod_cast lt_of_mul_lt_mul_left hu hd'.le
  let f := faceCol w (m*w 1) P
  have ht := top_of_mem hp h.vertex (by simp [wt_idx])
  have hf := ht.faceCol_ne hx.ne'
  have hdeg : f.natDegree = m := hp.faceCol_degree h.vertex hx hy
  have ho (t : K) : E ∣ f.rootMultiplicity t := h.orders hy hx.ne' hd ht t
  have hlt : f.rootMultiplicity z < m := lt_of_le_of_ne
    ((order_le_degree f z).trans_eq hdeg) (fun hz => hh ⟨z,full_multiplicity hf hdeg hz⟩)
  obtain ⟨k,hk⟩ := ho z
  have hk' : 0 < k := Nat.pos_of_mul_pos_left (hk ▸ (show 0 < f.rootMultiplicity z from hz))
  have hn' : k < W := Nat.lt_of_mul_lt_mul_left (by rwa [← hk,mul_comm E,← hm])
  have hgap := reduced_gaps (P := P) (A := m*w 1) hco hd' h₂ h₁
  have hne (ht' : z ≠ 0) : b*k ≤ W := by
    have hh' := (hgap.order_bound ht').trans_eq hdeg
    rw [hk,mul_left_comm,hm,mul_comm W] at hh'
    exact Nat.le_of_mul_le_mul_left hh' he
  refine ⟨a,b,k,d,z,ha,hb,hd',hco,h₁,h₂,hl,hu',hk',hn',?_,?_,hk,hne⟩
  · by_cases ht' : z = 0
    · subst z
      obtain ⟨t,_,hpos,hv⟩ := hgap.order_at_zero hf (hlt.trans_eq hdeg.symm)
      have hv' := Nat.mul_le_mul_left b (Nat.le_of_dvd hpos (ho t))
      rw [hdeg,hk] at hv
      left
      apply Nat.le_of_mul_le_mul_left _ he
      rw [mul_add,mul_comm E b,mul_comm E W,← hm]
      omega
    exact .inr (hne ht')
  · rw [← Int.natCast_dvd_natCast,Nat.cast_mul,Nat.cast_sub hl.le,Nat.cast_sub hu'.le,
      Nat.cast_mul,Nat.cast_mul]
    apply (mul_dvd_mul_iff_left (mul_pos hd' (Int.natCast_pos.mpr he)).ne').mp
    change (m:ℤ)*w 1-w 0*E ∣ (w 0*↑c-w 1)*↑(f.rootMultiplicity z) at hdiv
    rw [hm,h₁,h₂,hk] at hdiv
    push_cast at hdiv ⊢
    convert hdiv using 1 <;> ring

/-- For the height ratio three and area exponent four, every proper exterior
split with positive radial degree lies on the diagonal or at slope one half. -/
theorem OuterOrders.triple_four (h : OuterOrders P m E) (hm : m = 3*E)
    (hj : localJac E F P Q = MvPolynomial.C J*x K^n) (hn : J ≠ 0)
    (hc : n+4 = E+F) (hx : 0 < w 0) (hy : 0 < w 1) (hw : w 0 < 3*w 1)
    (hp : Level w P m) (hh : ¬ ∃ z : K, PureRow w P m z) :
    (w 0 = w 1 ∧ ∃ z : K, (faceCol w (m*w 1) P).rootMultiplicity z = 2*E) ∨
      w 0 = 2*w 1 := by
  have he := h.ep
  obtain ⟨a,b,k,d,z,ha,hb,_,_,h₁,h₂,hl,hu',hk',hn',hs,ht',hk,_⟩ :=
    h.reduced_pole hm hj hn hc (by omega) hx hy hw hp hh
  rcases allowed_four ha hb hl hu' hk' hn' hs ht' with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,_⟩
  · exact .inl ⟨h₂.trans h₁.symm,z,hk.trans (mul_comm _ _)⟩
  exact .inr (by rw [h₁,h₂]; push_cast; ring)

theorem OuterOrders.triple_jump {p : ℕ} (h : OuterOrders P m E) (hm : m = 3*E)
    (hj : localJac E F P Q = MvPolynomial.C J*x K^n) (hn : J ≠ 0)
    (hc : n+4 = E+F) (hl : 1 ≤ p) (hu : p ≤ 2) (hp : Level (dir p 1) P m)
    (hmono : MonoRow (dir p 1) P m) : Level (dir (p+1) 1) P m := by
  have hh := (hmono.top (dir (p+1) 1)).bound
  rw [wt_idx,Nat.cast_zero,zero_mul,zero_add] at hh
  by_contra he
  obtain ⟨u,t,hu',ht,hb,d,hd,hlt⟩ := hp.next hh he
  let v := blend (dir p 1) (dir (p+1) 1) u t
  have hx : v 0 = u*p+t*(p+1) := by simp [v,blend]
  have hy : v 1 = u+t := by simp [v,blend]
  have hv : 0 < v 1 := by omega
  have hv' : p*v 1 < v 0 := by rw [hx,hy]; linear_combination ht
  have hv'' : v 0 < (p+1)*v 1 := by rw [hx,hy]; linear_combination hu'
  rw [show u*(↑m*dir p 1 1)+t*(↑m*dir (p+1) 1 1) =
      ↑m*v 1 by rw [hy]; simp; ring] at hb hd
  have hv₁ : v 1 < v 0 := lt_of_le_of_lt (le_mul_of_one_le_left hv.le (by omega)) hv'
  have hv₂ : v 0 < 3*v 1 ∧ v 0 ≠ 2*v 1 := by
    interval_cases p <;> norm_num at hv' hv'' <;> omega
  change Level v P m at hb
  have he : ∃ z : K, PureRow v P m z := by
    by_contra hh'
    rcases h.triple_four hm hj hn hc (by omega) hv hv₂.1 hb hh' with ⟨h',_⟩|h' <;> omega
  obtain ⟨z,r,hr,hz⟩ := he
  have hd' := hb.faceCol_degree h.vertex (by omega : 0 < v 0) hv
  have hz' : (faceCol v (m*v 1) P).rootMultiplicity z = m := by
    rw [hz,rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hr)
      (pow_ne_zero _ (X_sub_C_ne_zero z))),rootMultiplicity_C,zero_add,
      rootMultiplicity_X_sub_C_pow]
  have hzero : z = 0 := by
    by_contra hne
    have ht := ((separated (p := 1) hv (by omega : 1*v 1 < v 0)
      (P := P) (A := m*v 1)).order_bound hne).trans_eq hd'
    rw [hz'] at ht
    have := h.ep
    omega
  rw [hzero] at hz'
  have hf := zero_mono hb h.vertex (by omega) hv hz'
  rw [hf.eq hd,wt_idx,Nat.cast_zero,zero_mul,zero_add] at hlt
  exact lt_irrefl _ hlt

end J2.Poles
