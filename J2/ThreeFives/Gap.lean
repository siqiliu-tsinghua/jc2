module

public import J2.Poles.Outward
public import J2.Poles.DoubleBox

/-! # Gaps in the threefold cover at the two reverse endpoints -/

@[expose] public section
noncomputable section
namespace J2.ThreeFives
open Polynomial Poles Residue

variable {K : Type*} [Field K] {P Q R : Plane K} {m n E F : ℕ}
    {w v : Weight} {a t : ℤ} {z J : K}

theorem spacing (g : Grid P 1 3 t) (hx : 0 < w 0) (hy : -w 0 < w 1) (hu : w 1 < 2*w 0)
    (hn : n = 2 ∨ n = 3 ∧ w 0 < 2*w 1) :
    Gaps n (faceCol w a P) := by
  intro i j hi hj hlt
  obtain ⟨d,hd,he⟩ := profile_hit (i := 1) hi
  obtain ⟨l,hl,he'⟩ := profile_hit (i := 1) hj
  obtain ⟨hd,hd'⟩ := mem_face_iff.mp hd
  obtain ⟨hl,hl'⟩ := mem_face_iff.mp hl
  have ht := g _ hd
  have ht' := g _ hl
  rw [wt_pair,he] at hd'
  rw [wt_pair,he'] at hl'
  rw [he] at ht
  rw [he'] at ht'
  by_contra! hh
  let k := (d 0:ℤ)-l 0+j-i
  have h₃ : 3 ∣ k := by dsimp [k]; omega
  have hk : k*w 0 = (j-(i:ℤ))*(w 1+w 0) := by
    unfold k
    linear_combination hd'-hl'
  rcases (show (j:ℤ)-i = 1 ∨ (j:ℤ)-i = 2 ∧ w 0 < 2*w 1 by omega) with h|⟨h,h'⟩
  · rw [h,one_mul] at hk
    have : 0 < k := pos_of_mul_pos_left (by omega : 0 < k*w 0) hx.le
    have : k < 3 := lt_of_mul_lt_mul_right (by omega) hx.le
    omega
  rw [h] at hk
  have : 3 < k := lt_of_mul_lt_mul_right (by omega) hx.le
  have : k < 6 := lt_of_mul_lt_mul_right (by omega) hx.le
  omega

theorem first_bound
    (ho : (faceCol (dir 1 2) (↑(2*E:ℕ)*2) P).rootMultiplicity 0 = m)
    (hv : m = E ∧ v = dir 1 (-1) ∨ m = 2*E ∧ v = dir 2 1) :
    Bound v (face (dir 1 2) (↑(2*E:ℕ)*2) P) (v 0*E) := by
  intro d hd
  have ht : (faceCol (dir 1 2) (↑(2*E:ℕ)*2) P).coeff (d 1) ≠ 0 :=
    profile_mem (homogeneous_face _ _ _) (by decide : (1:Fin 2) ≠ 0) (by decide) hd
  have hh := Polynomial.natTrailingDegree_le_of_ne_zero ht
  rw [row_order_zero] at ho
  have hw := (mem_face_iff.mp hd).2
  rw [wt_dir] at hw
  rcases hv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rw [wt_dir,dir_zero] <;> omega

theorem endpoint (h : Level (dir 1 2) P (2*E)) (r : RightOrders P (2*E) E)
    (ho : (faceCol (dir 1 2) (↑(2*E:ℕ)*2) P).rootMultiplicity 0 = m)
    (hv : m = E ∧ v = dir 1 (-1) ∨ m = 2*E ∧ v = dir 2 1) :
    ∃ p ∈ P.support, wt (dir 1 2) p = (↑(2*E:ℕ)*2) ∧ wt v p = v 0*E ∧ p 1 = m := by
  have hp : Bound (dir 1 2) P (↑(2*E:ℕ)*2) := h
  have htop := top_of_mem hp r.vertex (by simp [wt_idx])
  obtain ⟨p,hp',hy⟩ := profile_hit (i := 1)
    (Polynomial.coeff_natTrailingDegree_ne_zero.mpr (htop.faceCol_ne (by decide)))
  rw [row_order_zero] at ho
  change p 1 = (faceCol (dir 1 2) (↑(2*E:ℕ)*2) P).natTrailingDegree at hy
  rw [ho] at hy
  obtain ⟨hp',hw⟩ := mem_face_iff.mp hp'
  have hv' : wt v p = v 0*E := by
    rw [wt_dir] at hw
    rcases hv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rw [wt_dir,dir_zero] <;> omega
  exact ⟨p,hp',hw,hv',hy⟩

variable [CharZero K] [IsAlgClosed K]

theorem cap (h : Level (dir 1 2) P (2*E)) (g : Grid P 1 3 t) (r : RightOrders P (2*E) E)
    (ho : (faceCol (dir 1 2) (↑(2*E:ℕ)*2) P).rootMultiplicity 0 = m)
    (hv : m = E ∧ v = dir 1 (-1) ∧ n = 2 ∨ m = 2*E ∧ v = dir 2 1 ∧ n = 3) :
    Bound v P (v 0*E) := by
  have he := r.ep
  have hp : Bound (dir 1 2) P (↑(2*E:ℕ)*2) := h
  by_contra hh
  obtain ⟨i,j,hi,hj,hb,d,hd,hlt⟩ := hp.next (first_bound ho
    (hv.imp (fun k => ⟨k.1,k.2.1⟩) (fun k => ⟨k.1,k.2.1⟩))) hh
  let u := blend (dir 1 2) v i j
  let L := i*(↑(2*E:ℕ)*2)+j*(v 0*E)
  have hu : Top u P L := ⟨hb,MvPolynomial.support_nonempty.mp ⟨d,hd⟩⟩
  have hx : 0 < u 0 ∧ -u 0 < u 1 ∧ u 1 < 2*u 0 ∧ (n = 2 ∨ n = 3 ∧ u 0 < 2*u 1) := by
    unfold u
    rcases hv with ⟨_,rfl,rfl⟩|⟨_,rfl,rfl⟩ <;> simp [blend] <;> omega
  have hpos : u 0*E < L := by
    simp only [u,L,blend,dir_zero,Nat.cast_mul,Nat.cast_ofNat]
    linear_combination 3*mul_pos hi (Int.natCast_pos.mpr he : (0:ℤ) < E)
  have hd' : (faceCol u L P).coeff (d 1) ≠ 0 :=
    profile_mem (homogeneous_face _ _ _) (by decide : (1:Fin 2) ≠ 0) hx.1.ne' hd
  have hlow := Polynomial.natTrailingDegree_le_of_ne_zero hd'
  obtain ⟨l,hl,hl',hl₁⟩ := hu.faceCol_term hx.1.ne'
  have hbound : ∀ k ∈ P.support, wt u k = L → v 0*E ≤ wt v k := by
    intro k hk he'
    have hh' := hp _ hk
    rw [wt_blend] at he'
    unfold L at he'
    exact le_of_mul_le_mul_left (by
      linear_combination he'.symm + mul_le_mul_of_nonneg_left hh' hi.le) hj
  have hle := hbound _ hl hl'
  have hbig : d 1 < m ∧ (faceCol u L P).natDegree ≤ m := by
    have h₁ := hp l hl
    have h₂ := hp d (mem_face_iff.mp hd).1
    rw [wt_dir] at h₁ h₂
    rw [← hl₁]
    rcases hv with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩ <;>
      rw [wt_dir,dir_zero] at hle hlt <;> omega
  have hn : (faceCol u L P).natDegree = m := by
    obtain ⟨p,hp',hw,hv',hy⟩ := endpoint h r ho
      (hv.imp (fun k => ⟨k.1,k.2.1⟩) (fun k => ⟨k.1,k.2.1⟩))
    have hmem := hu.faceCol_order hx.1.ne' hp' (by rw [wt_blend,hw,hv'])
    omega
  have hg := spacing (a := L) g hx.1 hx.2.1 hx.2.2.1 hx.2.2.2
  obtain ⟨z,_,hz,hm⟩ := hg.order_at_zero (hu.faceCol_ne hx.1.ne') (by rw [row_order_zero]; omega)
  have := Nat.le_of_dvd hz (r.orders hx.1 hpos hu z)
  rcases hv with ⟨_,_,rfl⟩|⟨_,_,rfl⟩ <;> omega

omit [CharZero K] [IsAlgClosed K] in
theorem level_partner (h : Level (dir 1 2) P (2*E)) (r : RightOrders P (2*E) E)
    (o : Outward P E Q F F) (hq : Q ≠ 0) : Level (dir 1 2) Q (2*F) := by
  have he := r.ep
  obtain ⟨a,ha⟩ := top_exists (dir 1 2) hq
  have ht := top_of_mem h r.vertex (by simp [wt_idx])
  have hh := o (.inr (by decide)) (by simp; omega) ht ha
  refine ha.bound.mono (le_of_eq ?_)
  apply mul_left_cancel₀ (Int.natCast_ne_zero.mpr he.ne' : (E:ℤ) ≠ 0)
  push_cast at hh ⊢
  linear_combination hh

omit [CharZero K] [IsAlgClosed K] in
theorem cap_partner (h : Level (dir 1 2) P (2*E)) (r : RightOrders P (2*E) E)
    (o : Outward P E Q F F) (hq : Q ≠ 0) (hx : 0 < v 0) (hb : Bound v P (v 0*E))
    (ht : Top v (face (dir 1 2) (↑(2*E:ℕ)*2) P) (v 0*E)) :
    Bound v Q (v 0*F) := by
  let n := 4*(F:ℤ)+1
  have hn : 0 < n := by unfold n; omega
  let u := blend (dir 1 2) v 1 n
  have hu : 0 < u 0 := by have := mul_pos hn hx; simp [u,blend]; omega
  let L := ↑(2*E:ℕ)*2 + n*(v 0*E)
  have he := r.ep
  have hp : Top u P L := by
    obtain ⟨d,hd,hw⟩ := ht.realized
    obtain ⟨hd,heq⟩ := mem_face_iff.mp hd
    refine top_of_mem ?_ hd (by rw [wt_blend,hw,heq,one_mul])
    intro l hl
    rw [wt_blend,one_mul]
    exact add_le_add (h _ hl) (mul_le_mul_of_nonneg_left (hb _ hl) hn.le)
  have hpos : u 0*E < L := by
    simp only [L,u,blend,dir_zero,Nat.cast_mul,Nat.cast_ofNat]
    linear_combination 3*(Int.natCast_pos.mpr he : (0:ℤ) < E)
  obtain ⟨a,ha⟩ := top_exists u hq
  have hh := o (.inr hu) hpos hp ha
  have ht' : a = 4*F + n*(v 0*F) := by
    apply mul_left_cancel₀ (Int.natCast_ne_zero.mpr he.ne' : (E:ℤ) ≠ 0)
    simp only [L,u,blend,dir_zero,Nat.cast_mul,Nat.cast_ofNat] at hh
    linear_combination hh
  intro d hd
  have hle := ha.bound _ hd
  rw [ht',wt_blend,one_mul,wt_dir] at hle
  by_contra! hgt
  have ht'' := mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt hgt) hn.le
  rw [mul_add,mul_one] at ht''
  have : n = 4*F+1 := rfl
  omega

theorem both (h : Level (dir 1 2) P (2*E)) (g : Grid P 1 3 t) (r : RightOrders P (2*E) E)
    (o : Outward P E Q F F) (hq : Q ≠ 0)
    (ho : (faceCol (dir 1 2) (↑(2*E:ℕ)*2) P).rootMultiplicity 0 = m)
    (hv : m = E ∧ v = dir 1 (-1) ∨ m = 2*E ∧ v = dir 2 1) :
    Bound v P (v 0*E) ∧ Bound v Q (v 0*F) := by
  obtain ⟨p,hp,hw,he,_⟩ := endpoint h r ho hv
  have hb : Bound v P (v 0*E) := by
    rcases hv with hh|hh
    · exact cap h g r ho (n := 2) (.inl ⟨hh.1,hh.2,rfl⟩)
    exact cap h g r ho (n := 3) (.inr ⟨hh.1,hh.2,rfl⟩)
  refine ⟨hb,cap_partner h r o hq ?_ hb (top_of_mem (first_bound ho hv)
    (mem_face_iff.mpr ⟨hp,hw⟩) he)⟩
  rcases hv with ⟨_,rfl⟩|⟨_,rfl⟩ <;> decide

end J2.ThreeFives
