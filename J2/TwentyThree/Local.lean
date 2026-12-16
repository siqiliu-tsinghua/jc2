module

public import J2.TwentyThree.Angles
public import J2.Seventeen.Outside.Depths

/-! # The common step of eight after a further split -/

@[expose] public section
noncomputable section
namespace J2.TwentyThree
open Polynomial Poles Residue
open Seventeen (edge primitive_gaps reduce_level outside Sample Moments)

variable {K : Type*} [Field K] {P Q R G : Plane K} {H : K[X]} {J z : K}
    {m a b i j k γ : ℕ} {w : Weight}

variable {E c u v : ℕ}

variable [CharZero K] [IsAlgClosed K] (h : Column m γ P Q R H J)
include h

theorem Frame.source (r : Frame m P a b) (hl : 16*b < 2*m*a) (hu : a ≤ 2*b) (z : K) :
    ∃ (V : Plane K) (F : ℤ) (n : ℕ) (L : K), L ≠ 0 ∧ (n:ℤ) = ↑(2*m*a-16*b:ℕ)+F+↑(2*b-a:ℕ) ∧
      localJac ↑(2*m*a-16*b:ℕ) F (center z (outside m P a b)) V = MvPolynomial.C L*x K^n := by
  have hw : inward (-(a:ℤ)) (-(b:ℤ)) = dir b a := by ext i; fin_cases i <;> simp
  have hp : Bound (inward (-(a:ℤ)) (-(b:ℤ))) P (↑(2*m:ℕ)*(a:ℤ)) := by rw [hw]; exact r.level
  have hq : Bound (inward (-(a:ℤ)) (-(b:ℤ))) Q (↑(3*m:ℕ)*(a:ℤ)) := by
    rw [hw]; exact h.guide r.ap hl r.level
  have hj := inward_source hp hq (E := 16) (F := 24) (n := 38) h.equation
  rw [hw,show -(b:ℤ)*16+↑(2*m:ℕ)*(a:ℤ) = ↑(2*m*a-16*b:ℕ) by omega] at hj
  have : (↑(3*m:ℕ):ℤ)*a*2 = (↑(2*m:ℕ):ℤ)*a*3 := by push_cast; ring
  refine ⟨center z (reindex (dir b a) (↑(3*m:ℕ)*(a:ℤ)) 1 Q),-(b:ℤ)*24+↑(3*m:ℕ)*(a:ℤ),
    (↑(2*m:ℕ)*(a:ℤ)+↑(3*m:ℕ)*(a:ℤ)+ -(a:ℤ)+ -(b:ℤ)*38).toNat,_,mul_ne_zero
      (Int.cast_ne_zero.mpr (by have := r.bp; omega : -(b:ℤ) ≠ 0)) h.jn,by omega,?_⟩
  unfold outside center
  rw [localJac_subst_y,hj]
  simp [J2.y]

theorem Frame.origin_orders (r : Frame m P a b)
    (hz : (edge m P a b).rootMultiplicity 0 = k)
    (hu : 0 < u) (hv : u < v) (he : u*k < v*(2*m*a-16*b))
    (hp : Bound (inward u v) (center 0 (outside m P a b)) (-((u:ℤ)*k))) (x : K) :
    8 ∣ (col (front (center 0 (outside m P a b)) k u v)).rootMultiplicity x := by
  have ht := (r.starts hz).top hp
  have hc : center (0:K) = AlgHom.id K (Plane K) := by ext i; fin_cases i <;> simp [center]
  rw [hc,AlgHom.id_apply] at ht ⊢
  obtain ⟨hw,hw'⟩ := r.level.return_face (by rw [dir_zero]; have := r.bp; omega)
    (by omega : (v:ℤ) ≠ 0) ht
  have hl : 16*b < 2*m*a := by
    have : 0 < v*(2*m*a-16*b) := lt_of_le_of_lt (Nat.zero_le _) he
    have := Nat.pos_of_mul_pos_left this
    omega
  have he' : (v:ℤ)*b*16 < v*(↑(2*m:ℕ)*a)+ -((u:ℤ)*k) := by
    have hv' := Int.ofNat_lt.mpr he
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hl.le,Nat.cast_mul,Nat.cast_mul] at hv'
    push_cast at hv' ⊢
    linear_combination hv'
  have hy : (u:ℤ) < v*(a:ℤ) := by exact_mod_cast
    (hv.trans_le (Nat.le_mul_of_pos_right v r.ap))
  obtain ⟨_,ho⟩ := h.tall.outer (layer_border h.second (h.monic.pow 3).ne_zero 24)
    h.jn (by decide : ((38:ℕ):ℤ) = 16+24-2) h.equation
  have hb : (v:ℤ)*b ≠ 0 := mul_ne_zero (by omega) (by have := r.bp; omega)
  have hd := (ho (by simp; omega) hb he' hw x).2
  rw [hw'] at hd
  change (16:ℤ) ∣ 2*((col (front (outside m P a b) k u v)).rootMultiplicity x:ℤ) at hd
  omega

theorem Frame.moved_orders (r : Frame m P 1 b) (hl : 16*b < 2*m)
    (hz : (edge m P 1 b).rootMultiplicity z = k) (hk : 0 < k)
    (hu : 0 < u) (hv : u < v) (he : u*k < v*(2*m-16*b))
    (hp : Bound (inward u v) (center z (outside m P 1 b)) (-((u:ℤ)*k))) (x : K) :
    8 ∣ (col (front (center z (outside m P 1 b)) k u v)).rootMultiplicity x := by
  let t : Arc K := ⟨b,u,v,y K+MvPolynomial.C z,z,by exact_mod_cast r.bp,by omega,
    by omega,by simp,by simp [y]⟩
  have ht : Top t.outer P (↑(2*m:ℕ)*↑(1:ℕ)) := top_of_mem r.level h.vertex (by simp [wt_idx])
  have hd : 0 < t.b*(↑(2*m:ℕ)*↑(1:ℕ)-t.s*16)-t.a*k := by
    rw [Nat.cast_one,mul_one]
    change 0 < (v:ℤ)*(↑(2*m:ℕ)-b*16)-u*k
    have hh := Int.ofNat_lt.mpr he
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_mul] at hh
    rw [sub_pos,mul_comm (b:ℤ)]
    exact hh
  have hh := Arc.focus ht (by rw [Nat.cast_one,mul_one]; change (b:ℤ)*16 < ↑(2*m:ℕ); omega) hk hz hp hd
  have hs := hh.orders h.tall (layer_border h.second (h.monic.pow 3).ne_zero 24) h.jn
    (by decide : ((38:ℕ):ℤ) = 16+24-2) h.equation x
  change (16:ℤ) ∣ 2*((col (front (center z (outside m P 1 b)) k u v)).rootMultiplicity x:ℤ) at hs
  omega

theorem Frame.cluster (r : Frame m P a b) (hl : 16*b < 2*m*a) (hu : a ≤ 2*b)
    (hz : (edge m P a b).rootMultiplicity z = k) (hk : 0 < k) (ho : z = 0 ∨ a = 1) :
    Seventeen.Cluster (center z (outside m P a b)) (2*m*a-16*b) (2*b-a) k 8 := by
  refine ⟨r.starts hz,hk,r.source h hl hu z,?_⟩
  rcases ho with rfl|rfl
  · exact fun {_ _} => r.origin_orders h hz
  simp only [mul_one] at hl ⊢
  exact fun {_ _} => r.moved_orders h hl hz hk

end J2.TwentyThree
