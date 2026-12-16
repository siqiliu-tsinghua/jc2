module

public import J2.Poles.ReindexFace
public import J2.Transfer.Translated
public import J2.Seventeen.Outside.Sample

/-! # The inherited step on a second edge at the zero center -/

@[expose] public section
noncomputable section
namespace J2.Seventeen
open Polynomial Poles Residue

variable {K : Type*} [Field K] {P Q R G : Plane K} {H : K[X]} {J z : K}
    {m a b i j k γ : ℕ} {w : Weight}

variable {E c u v : ℕ}

/-- A centered outer group with a common multiplicity divisor on further faces. -/
structure Cluster (P : Plane K) (E c k : ℕ) (step : ℕ := 6) : Prop where
  start : Starts P k
  positive : 0 < k
  source : ∃ (Q : Plane K) (F : ℤ) (n : ℕ) (J : K), J ≠ 0 ∧ (n:ℤ) = E+F+c ∧
    localJac E F P Q = MvPolynomial.C J*x K^n
  orders : ∀ {u v : ℕ}, 0 < u → u < v → u*k < v*E →
    Bound (inward u v) P (-((u:ℤ)*k)) →
    ∀ z : K, step ∣ (col (front P k u v)).rootMultiplicity z

theorem Frame.starts {stride : ℕ} (r : Frame m P a b stride) (hz : (edge m P a b).rootMultiplicity z = k) :
    Starts (center z (outside m P a b)) k := by
  constructor
  · rw [border_center,r.border_eq]
    exact mt (comp_X_add_C_eq_zero_iff (t := z)).mp r.ne
  rw [border_center,r.border_eq,← rootMultiplicity_eq_natTrailingDegree,hz]

variable [CharZero K] [IsAlgClosed K] (h : Column m γ P Q R H J)
include h

theorem Frame.source (r : Frame m P a b) (hl : 12*b < 2*m*a) (hu : a ≤ 2*b) (z : K) :
    ∃ (V : Plane K) (F : ℤ) (n : ℕ) (L : K), L ≠ 0 ∧ (n:ℤ) = ↑(2*m*a-12*b:ℕ)+F+↑(2*b-a:ℕ) ∧
      localJac ↑(2*m*a-12*b:ℕ) F (center z (outside m P a b)) V = MvPolynomial.C L*x K^n := by
  have hw : inward (-(a:ℤ)) (-(b:ℤ)) = dir b a := by ext i; fin_cases i <;> simp
  have hp : Bound (inward (-(a:ℤ)) (-(b:ℤ))) P (↑(2*m:ℕ)*(a:ℤ)) := by rw [hw]; exact r.level
  have hq : Bound (inward (-(a:ℤ)) (-(b:ℤ))) Q (↑(3*m:ℕ)*(a:ℤ)) := by
    rw [hw]; exact h.guide r.ap hl r.level
  have hj := inward_source hp hq (E := 12) (F := 18) (n := 28) h.equation
  rw [hw,show -(b:ℤ)*12+↑(2*m:ℕ)*(a:ℤ) = ↑(2*m*a-12*b:ℕ) by omega] at hj
  have : (↑(3*m:ℕ):ℤ)*a*2 = (↑(2*m:ℕ):ℤ)*a*3 := by push_cast; ring
  refine ⟨center z (reindex (dir b a) (↑(3*m:ℕ)*(a:ℤ)) 1 Q),-(b:ℤ)*18+↑(3*m:ℕ)*(a:ℤ),
    (↑(2*m:ℕ)*(a:ℤ)+↑(3*m:ℕ)*(a:ℤ)+ -(a:ℤ)+ -(b:ℤ)*28).toNat,_,mul_ne_zero
      (Int.cast_ne_zero.mpr (by have := r.bp; omega : -(b:ℤ) ≠ 0)) h.jn,by omega,?_⟩
  unfold outside center
  rw [localJac_subst_y,hj]
  simp [J2.y]

theorem Frame.origin_orders (r : Frame m P a b)
    (hz : (edge m P a b).rootMultiplicity 0 = k)
    (hu : 0 < u) (hv : u < v) (he : u*k < v*(2*m*a-12*b))
    (hp : Bound (inward u v) (center 0 (outside m P a b)) (-((u:ℤ)*k))) (x : K) :
    6 ∣ (col (front (center 0 (outside m P a b)) k u v)).rootMultiplicity x := by
  have ht := (r.starts hz).top hp
  have hc : center (0:K) = AlgHom.id K (Plane K) := by ext i; fin_cases i <;> simp [center]
  rw [hc,AlgHom.id_apply] at ht ⊢
  obtain ⟨hw,hw'⟩ := r.level.return_face (by rw [dir_zero]; have := r.bp; omega)
    (by omega : (v:ℤ) ≠ 0) ht
  have hl : 12*b < 2*m*a := by
    have : 0 < v*(2*m*a-12*b) := lt_of_le_of_lt (Nat.zero_le _) he
    have := Nat.pos_of_mul_pos_left this
    omega
  have he' : (v:ℤ)*b*12 < v*(↑(2*m:ℕ)*a)+ -((u:ℤ)*k) := by
    have hv' := Int.ofNat_lt.mpr he
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hl.le,Nat.cast_mul,Nat.cast_mul] at hv'
    push_cast at hv' ⊢
    linear_combination hv'
  have hy : (u:ℤ) < v*(a:ℤ) := by exact_mod_cast
    (hv.trans_le (Nat.le_mul_of_pos_right v r.ap))
  obtain ⟨_,ho⟩ := h.tall.outer (layer_border h.second (h.monic.pow 3).ne_zero 18)
    h.jn (by decide : ((28:ℕ):ℤ) = 12+18-2) h.equation
  have hb : (v:ℤ)*b ≠ 0 := mul_ne_zero (by omega) (by have := r.bp; omega)
  have hd := (ho (by simp; omega) hb he' hw x).2
  rw [hw'] at hd
  change (12:ℤ) ∣ 2*((col (front (outside m P a b) k u v)).rootMultiplicity x:ℤ) at hd
  omega

theorem Frame.moved_orders (r : Frame m P 1 b) (hl : 12*b < 2*m)
    (hz : (edge m P 1 b).rootMultiplicity z = k) (hk : 0 < k)
    (hu : 0 < u) (hv : u < v) (he : u*k < v*(2*m-12*b))
    (hp : Bound (inward u v) (center z (outside m P 1 b)) (-((u:ℤ)*k))) (x : K) :
    6 ∣ (col (front (center z (outside m P 1 b)) k u v)).rootMultiplicity x := by
  let t : Arc K := ⟨b,u,v,y K+MvPolynomial.C z,z,by exact_mod_cast r.bp,by omega,
    by omega,by simp,by simp [y]⟩
  have ht : Top t.outer P (↑(2*m:ℕ)*↑(1:ℕ)) := top_of_mem r.level h.vertex (by simp [wt_idx])
  have hd : 0 < t.b*(↑(2*m:ℕ)*↑(1:ℕ)-t.s*12)-t.a*k := by
    rw [Nat.cast_one,mul_one]
    change 0 < (v:ℤ)*(↑(2*m:ℕ)-b*12)-u*k
    have hh := Int.ofNat_lt.mpr he
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_mul] at hh
    rw [sub_pos,mul_comm (b:ℤ)]
    exact hh
  have hh := Arc.focus ht (by rw [Nat.cast_one,mul_one]; change (b:ℤ)*12 < ↑(2*m:ℕ); omega) hk hz hp hd
  have hs := hh.orders h.tall (layer_border h.second (h.monic.pow 3).ne_zero 18) h.jn
    (by decide : ((28:ℕ):ℤ) = 12+18-2) h.equation x
  change (12:ℤ) ∣ 2*((col (front (center z (outside m P 1 b)) k u v)).rootMultiplicity x:ℤ) at hs
  omega

theorem Frame.cluster (r : Frame m P a b) (hl : 12*b < 2*m*a) (hu : a ≤ 2*b)
    (hz : (edge m P a b).rootMultiplicity z = k) (hk : 0 < k) (ho : z = 0 ∨ a = 1) :
    Cluster (center z (outside m P a b)) (2*m*a-12*b) (2*b-a) k := by
  refine ⟨r.starts hz,hk,r.source h hl hu z,?_⟩
  rcases ho with rfl|rfl
  · exact fun {_ _} => r.origin_orders h hz
  simp only [mul_one] at hl ⊢
  exact fun {_ _} => r.moved_orders h hl hz hk

end J2.Seventeen
