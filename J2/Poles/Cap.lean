module

public import J2.Cover.Orbit
public import J2.Poles.Spacing

/-! # The last part of the outer sector at height (r+1)E

On a face of weight (p,1), every nonzero root accounts for a whole
rotation orbit. Hence the horizontal span, too, is divisible by the step.
At weight (r,1) this leaves just two possible right endpoints.
-/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P : Plane K} {p m E : ℕ} {a : ℤ} {w : Weight}

open Polynomial in
theorem span_dvd (hp : 0 < p) (ht : Top (dir p 1) P a)
    (hd : ∀ z : K, z ≠ 0 → E ∣ (faceCol (dir p 1) a P).rootMultiplicity z) :
    let g := faceCol (dir p 1) a P
    p*E ∣ g.natDegree-g.rootMultiplicity 0 := by
  let g := faceCol (dir p 1) a P
  have hg : g ≠ 0 := ht.faceCol_ne (by simp [hp.ne'])
  obtain ⟨f,hf,h₀⟩ := order_factor hg 0
  rw [map_zero,sub_zero] at hf
  let e := g.rootMultiplicity 0
  have he : g.coeff e ≠ 0 := by
    unfold e; rw [row_order_zero]
    exact coeff_natTrailingDegree_ne_zero.mpr hg
  obtain ⟨d,hmem,hy⟩ := profile_hit (i := 1) he
  have hw := (mem_face_iff.mp hmem).2
  rw [wt_dir,hy,mul_one] at hw
  have hs := expand_contract_of_support (f := f) hp (by
    intro i hi
    have hl : g.coeff (i+e) ≠ 0 := by
      conv_lhs => arg 1; rw [hf]
      rw [coeff_X_pow_mul]; exact hi
    obtain ⟨s,hs,hs'⟩ := profile_hit (i := 1) hl
    have hw' := (mem_face_iff.mp hs).2
    rw [wt_dir,hs',mul_one,Nat.cast_add] at hw'
    rw [← Int.natCast_dvd_natCast]
    refine ⟨(d 0:ℤ)-s 0,?_⟩
    linear_combination hw'-hw)
  have ho : Orbits g (contract p f) p e := by
    refine ⟨hp,?_,by rw [← hs]; exact hf⟩
    have hh := congrArg (eval 0) hs
    rw [expand_eval,zero_pow hp.ne'] at hh
    exact hh ▸ h₀
  have hdz := mass_dvd (k := E) ho.ne (fun z hz => by
    obtain ⟨t,hn,he⟩ := ho.realize z hz
    rw [← he]; exact hd _ hn)
  rw [rootMultiplicity_eq_zero ho.nz,Nat.sub_zero] at hdz
  change p*E ∣ g.natDegree-e
  rw [ho.total,Nat.add_sub_cancel_left]
  exact Nat.mul_dvd_mul_left _ hdz

structure Sector (P : Plane K) (m E : ℕ) : Prop where
  ep : 0 < E
  triple : m = 3*E
  vertex : idx 0 m ∈ P.support
  orders : ∀ ⦃w : Weight⦄ ⦃a : ℤ⦄, 0 < w 1 → w 0 ≠ 0 → w 0*E < a → Top w P a →
    ∀ z : K, E ∣ (faceCol w a P).rootMultiplicity z

structure OuterOrders (P : Plane K) (m E : ℕ) : Prop where
  ep : 0 < E
  vertex : idx 0 m ∈ P.support
  orders : ∀ ⦃w : Weight⦄ ⦃a : ℤ⦄, 0 < w 1 → w 0 ≠ 0 → w 0*E < a → Top w P a →
    ∀ z : K, E ∣ (faceCol w a P).rootMultiplicity z

omit [CharZero K] [IsAlgClosed K] in
theorem Sector.outer (h : Sector P m E) : OuterOrders P m E :=
  ⟨h.ep,h.vertex,h.orders⟩

namespace OuterOrders
variable (h : OuterOrders P m E) {k : ℕ} (hk : 2 ≤ k) (hm : m = k*E+E)
include h hk hm

theorem endpoint (hp : Level (dir k 1) P m) :
    let g := faceCol (dir k 1) m P
    g.rootMultiplicity 0 = m ∨ g.rootMultiplicity 0 = E := by
  let g := faceCol (dir k 1) m P
  have hk' : 0 < (k:ℤ) := by omega
  have hmk : (m:ℤ) = k*(E:ℤ)+E := by exact_mod_cast hm
  have he := h.ep
  have ht : Top (dir k 1) P m := top_of_mem (by simpa [Level] using hp) h.vertex (by simp [wt_idx])
  have hd : g.natDegree = m := by
    simpa [g] using hp.faceCol_degree h.vertex (by simp; omega) (by simp)
  have ha : dir k 1 0*(E:ℤ) < m := by rw [dir_zero]; omega
  have ht' : Top (dir k 1) P m := ht
  have hv : k*E ∣ g.natDegree-g.rootMultiplicity 0 :=
    span_dvd (by omega : 0 < k) ht' (fun z _ => h.orders (by simp) (by simp; omega) ha ht z)
  have hh := order_le_degree g 0
  obtain ⟨r,hr⟩ := hv
  have hr' : r ≤ 1 := by
    by_contra! hn
    have h₁ := Nat.mul_le_mul_right E hk
    have := Nat.mul_le_mul_left (k*E) (by omega : 2 ≤ r)
    omega
  change g.rootMultiplicity 0 = m ∨ g.rootMultiplicity 0 = E
  rcases Nat.eq_zero_or_pos r with hz|hz
  · rw [hz,mul_zero] at hr; omega
  · rw [show r = 1 by omega,mul_one] at hr; omega

omit hk in
theorem cap_of_endpoint (hk : 1 ≤ k) (hp : Level (dir k 1) P m)
    (hend : (faceCol (dir k 1) m P).rootMultiplicity 0 = m ∨
      (faceCol (dir k 1) m P).rootMultiplicity 0 = E) : Bound (axis 0) P E := by
  have hE := h.ep
  have hk' : 0 < (k:ℤ) := by omega
  have hmk : (m:ℤ) = k*(E:ℤ)+E := by exact_mod_cast hm
  have ht : Top (dir k 1) P m := top_of_mem (by simpa [Level] using hp) h.vertex (by simp [wt_idx])
  let g := faceCol (dir k 1) m P
  have hn : g ≠ 0 := ht.faceCol_ne (by simp; omega)
  have h₀ : g.rootMultiplicity 0 = m ∨ g.rootMultiplicity 0 = E := hend
  rw [row_order_zero] at h₀
  obtain ⟨p,hv,hy⟩ := profile_hit (i := 1) (Polynomial.coeff_natTrailingDegree_ne_zero.mpr hn)
  obtain ⟨hv,hx⟩ := mem_face_iff.mp hv
  rw [wt_dir] at hx
  change p 1 = g.natTrailingDegree at hy
  have hcase : p 0 = 0 ∧ p 1 = m ∨ p 0 = E ∧ p 1 = E := by
    rcases h₀ with h₀|h₀
    · exact .inl ⟨by
        have : (p 0:ℤ)*k = 0 := by omega
        exact_mod_cast (mul_eq_zero.mp this).resolve_right hk'.ne',by omega⟩
    · exact .inr ⟨by
        apply Nat.cast_injective (R := ℤ)
        apply mul_right_cancel₀ hk'.ne'
        rw [mul_comm (E:ℤ)]
        omega,by omega⟩
  have hfirst : Bound (axis 0) (face (dir k 1) m P) (p 0) := by
    intro t ht'
    have hh : g.coeff (t 1) ≠ 0 := profile_mem (homogeneous_face _ _ _)
      (by decide : (1:Fin 2) ≠ 0) (by simp; omega) ht'
    have := Polynomial.natTrailingDegree_le_of_ne_zero hh
    have hh' := (mem_face_iff.mp ht').2
    rw [wt_dir] at hh'
    rw [wt_axis]
    apply le_of_mul_le_mul_right _ hk'
    omega
  by_contra hnot
  have hnot' : ¬Bound (axis 0) P (p 0) := fun hb => hnot (hb.mono (by omega))
  obtain ⟨u,t,hu,ht',hb,d,hmem,hd'⟩ := ht.bound.next hfirst hnot'
  let v := blend (dir k 1) (axis 0) u t
  let L := u*(m:ℤ)+t*(p 0:ℤ)
  have vx : v 0 = u*k+t := by simp [v,blend,axis]
  have uk := mul_pos hu hk'
  have vy : v 1 = u := by simp [v,blend,axis]
  change Bound v P L at hb
  change d ∈ (face v L P).support at hmem
  have htop : Top v P L := ⟨hb,support_nonempty.mp ⟨d,hmem⟩⟩
  rw [wt_axis] at hd'
  have hbound (s : Exponent) (hs : s ∈ (face v L P).support) :
      p 0 ≤ s 0 ∧ s 1 ≤ p 1 ∧ (p 0 < s 0 → s 1 < p 1) := by
    obtain ⟨hs,he⟩ := mem_face_iff.mp hs
    have hh := ht.bound _ hs
    rw [wt_blend,wt_axis] at he
    have hx' : (p 0:ℤ) ≤ s 0 := le_of_mul_le_mul_left
      (by have := mul_le_mul_of_nonneg_left hh hu.le; unfold L at he; omega : t*(p 0:ℤ) ≤ t*s 0) ht'
    rw [wt_dir] at hh
    have hle := mul_le_mul_of_nonneg_right hx' hk'.le
    refine ⟨by omega,by omega,fun hs => ?_⟩
    have := mul_lt_mul_of_pos_right (Int.ofNat_lt.mpr hs) hk'
    omega
  have hdegree : (faceCol v L P).natDegree ≤ p 1 := by
    obtain ⟨s,hs,he,hy'⟩ := htop.faceCol_term (by omega)
    exact hy' ▸ (hbound s (mem_face_iff.mpr ⟨hs,he⟩)).2.1
  have hdeg' : p 1 ≤ (faceCol v L P).natDegree := htop.faceCol_order (by omega) hv (by
    rw [wt_blend,wt_axis,wt_dir,hx])
  have hord : (faceCol v L P).rootMultiplicity 0 < (faceCol v L P).natDegree := by
    rw [row_order_zero]
    have hh : (faceCol v L P).coeff (d 1) ≠ 0 := profile_mem (homogeneous_face _ _ _)
      (by decide : (1:Fin 2) ≠ 0) (by omega) hmem
    exact (Polynomial.natTrailingDegree_le_of_ne_zero hh).trans_lt
      (((hbound d hmem).2.2 (by omega)).trans_le hdeg')
  have hL : v 0*(E:ℤ) < L := by
    by_contra! hle
    apply hnot
    intro s hs
    have hh := hb _ hs
    rw [wt_pair] at hh
    rw [wt_axis]
    apply le_of_mul_le_mul_right _ (by omega : 0 < v 0)
    have := mul_nonneg (Int.natCast_nonneg (s 1)) (by omega : 0 ≤ v 1)
    linear_combination hh + hle + this
  have hpos : 0 < v 1 := by omega
  have hx' : (k:ℤ)*v 1 < v 0 := by rw [mul_comm,vy]; omega
  have hle : v 1 < v 0 := by nlinarith
  have hn' := htop.faceCol_ne (by omega)
  have hdv (z : K) (hz : 0 < (faceCol v L P).rootMultiplicity z) := Nat.le_of_dvd hz (h.orders hpos (by omega) hL htop z)
  rcases hcase with ⟨hp₀,hp₁⟩|⟨hp₀,hp₁⟩
  · have hlt : v 0 < (k+1)*v 1 := by
      unfold L at hL
      rw [hp₀,Nat.cast_zero,mul_zero,add_zero,hmk] at hL
      apply lt_of_mul_lt_mul_right _ (Int.natCast_nonneg E)
      rw [vy]
      linear_combination hL
    obtain ⟨z,_,hz,hh⟩ := (between (p := k) hpos hx' hlt (by omega)).order_at_zero hn' hord
    have := Nat.mul_le_mul_left (k+2) (hdv z hz)
    rw [Nat.add_mul] at this
    omega
  · obtain ⟨z,_,hz,hh⟩ :=
      (faceCol_gaps hpos (by omega) L P).order_at_zero hn' hord
    have := hdv z hz
    omega

theorem cap (hp : Level (dir k 1) P m) : Bound (axis 0) P E :=
  h.cap_of_endpoint hm (by omega) hp (h.endpoint hk hm hp)

end OuterOrders

theorem Sector.cap (h : Sector P m E) (hp : Level (dir 2 1) P m) :
    Bound (axis 0) P E :=
  h.outer.cap (k := 2) (by decide) (by have := h.triple; omega) hp

end J2.Poles
