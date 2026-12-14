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
    {a b i j k γ : ℕ} {w : Weight}

variable {E c u v : ℕ}

structure Cluster (P : Plane K) (E c k : ℕ) : Prop where
  start : Starts P k
  positive : 0 < k
  source : ∃ (Q : Plane K) (F : ℤ) (n : ℕ) (J : K), J ≠ 0 ∧ (n:ℤ) = E+F+c ∧
    localJac E F P Q = MvPolynomial.C J*x K^n
  orders : ∀ {u v : ℕ}, 0 < u → u < v → u*k < v*E →
    Bound (inward u v) P (-((u:ℤ)*k)) →
    ∀ z : K, 6 ∣ (col (front P k u v)).rootMultiplicity z

theorem Frame.starts (r : Frame P a b) (hz : (edge P a b).rootMultiplicity z = k) :
    Starts (center z (outside P a b)) k := by
  constructor
  · rw [border_center,r.border_eq]
    exact mt (comp_X_add_C_eq_zero_iff (t := z)).mp r.ne
  rw [border_center,r.border_eq,← rootMultiplicity_eq_natTrailingDegree,hz]

variable [CharZero K] [IsAlgClosed K] (h : Column 21 γ P Q R H J)
include h

theorem Frame.source (r : Frame P a b) (hl : 2*b < 7*a) (hu : a ≤ 2*b) (z : K) :
    ∃ (V : Plane K) (F : ℤ) (n : ℕ) (L : K), L ≠ 0 ∧ (n:ℤ) = ↑(42*a-12*b:ℕ)+F+↑(2*b-a:ℕ) ∧
      localJac ↑(42*a-12*b:ℕ) F (center z (outside P a b)) V = MvPolynomial.C L*x K^n := by
  have hw : inward (-(a:ℤ)) (-(b:ℤ)) = dir b a := by ext i; fin_cases i <;> simp
  have hp : Bound (inward (-(a:ℤ)) (-(b:ℤ))) P (42*(a:ℤ)) := by rw [hw]; exact r.level
  have hq : Bound (inward (-(a:ℤ)) (-(b:ℤ))) Q (63*(a:ℤ)) := by
    rw [hw]; exact h.guide r.ap hl r.level
  have hj := inward_source hp hq (E := 12) (F := 18) (n := 28) h.equation
  rw [hw,show -(b:ℤ)*12+42*a = ↑(42*a-12*b:ℕ) by omega] at hj
  refine ⟨center z (reindex (dir b a) (63*(a:ℤ)) 1 Q),-(b:ℤ)*18+63*a,
    (42*a+63*a+ -(a:ℤ)+ -(b:ℤ)*28).toNat,_,mul_ne_zero
      (Int.cast_ne_zero.mpr (by have := r.bp; omega : -(b:ℤ) ≠ 0)) h.jn,by omega,?_⟩
  unfold outside center
  rw [localJac_subst_y,hj]
  simp [J2.y]

theorem Frame.origin_orders (r : Frame P a b)
    (hz : (edge P a b).rootMultiplicity 0 = k)
    (hu : 0 < u) (hv : u < v) (he : u*k < v*(42*a-12*b))
    (hp : Bound (inward u v) (center 0 (outside P a b)) (-((u:ℤ)*k))) (x : K) :
    6 ∣ (col (front (center 0 (outside P a b)) k u v)).rootMultiplicity x := by
  have ht := (r.starts hz).top hp
  have hc : center (0:K) = AlgHom.id K (Plane K) := by ext i; fin_cases i <;> simp [center]
  rw [hc,AlgHom.id_apply] at ht ⊢
  obtain ⟨hw,hw'⟩ := r.level.return_face (by rw [dir_zero]; have := r.bp; omega)
    (by omega : (v:ℤ) ≠ 0) ht
  have hl : 12*b < 42*a := by
    have : 0 < v*(42*a-12*b) := lt_of_le_of_lt (Nat.zero_le _) he
    have := Nat.pos_of_mul_pos_left this
    omega
  have he' : (v:ℤ)*b*12 < v*(↑(42:ℕ)*a)+ -((u:ℤ)*k) := by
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
  change (12:ℤ) ∣ 2*((col (front (outside P a b) k u v)).rootMultiplicity x:ℤ) at hd
  omega

theorem Frame.moved_orders (r : Frame P 1 b) (hl : 2*b < 7)
    (hz : (edge P 1 b).rootMultiplicity z = k) (hk : 0 < k)
    (hu : 0 < u) (hv : u < v) (he : u*k < v*(42-12*b))
    (hp : Bound (inward u v) (center z (outside P 1 b)) (-((u:ℤ)*k))) (x : K) :
    6 ∣ (col (front (center z (outside P 1 b)) k u v)).rootMultiplicity x := by
  let t : Arc K := ⟨b,u,v,y K+MvPolynomial.C z,z,by exact_mod_cast r.bp,by omega,
    by omega,by simp,by simp [y]⟩
  have ht : Top t.outer P 42 := top_of_mem r.level h.vertex (by simp [wt_idx])
  have hd : 0 < t.b*(42-t.s*12)-t.a*k := by
    change 0 < (v:ℤ)*(42-b*12)-u*k
    have hh := Int.ofNat_lt.mpr he
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_mul] at hh
    rw [sub_pos,mul_comm (b:ℤ)]
    exact hh
  have hh := Arc.focus ht (by change (b:ℤ)*12 < 42; omega) hk hz hp hd
  have hs := hh.orders h.tall (layer_border h.second (h.monic.pow 3).ne_zero 18) h.jn
    (by decide : ((28:ℕ):ℤ) = 12+18-2) h.equation x
  change (12:ℤ) ∣ 2*((col (front (center z (outside P 1 b)) k u v)).rootMultiplicity x:ℤ) at hs
  omega

theorem Frame.cluster (r : Frame P a b) (hl : 2*b < 7*a) (hu : a ≤ 2*b)
    (hz : (edge P a b).rootMultiplicity z = k) (hk : 0 < k) (ho : z = 0 ∨ a = 1) :
    Cluster (center z (outside P a b)) (42*a-12*b) (2*b-a) k := by
  refine ⟨r.starts hz,hk,r.source h hl hu z,?_⟩
  rcases ho with rfl|rfl
  · exact fun {_ _} => r.origin_orders h hz
  exact fun {_ _} => r.moved_orders h (by omega) hz hk

end J2.Seventeen
