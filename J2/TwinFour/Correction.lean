module

public import J2.TwinFour.Sites
public import J2.Coefficients.Cone

/-! # The degree-thirty-two corrected polynomial and its first two source coefficients -/

@[expose] public section
noncomputable section
namespace J2.TwinFour
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] {P Q H T U V W R A B L M N : Plane K}
    {z w α β a b s t u v c d e l p q r J : K} {f g h F G D : K[X]} {i j k m n : ℕ}
variable {Φ : ℕ → Plane K → Plane K → Plane K}

theorem expansion_bound (e : Expansion 2 3 Φ)
    (hp : Bound ordinary P 36) (hq : Bound ordinary Q 54) :
    Bound ordinary (Φ 18 P Q) 108 := by
  induction e with
  | base => exact (hq.pow 2).sub (hp.pow 3)
  | @sub F u v k _ _ he α ih =>
    refine ih.sub ((((bound_x K ordinary).pow (k*18)).mul
        ((hp.pow u).mul (hq.pow v))).C_mul α |>.mono ?_)
    rw [show ordinary 0 = 1 from rfl]
    omega

theorem expansion_base (e : Expansion 2 3 Φ) (P Q : Plane K) :
    ∃ R, Φ 9 P Q = Q^2-P^3 + x K^2*R := by
  induction e with
  | base => exact ⟨0,by ring⟩
  | @sub F u v k _ hk he α ih =>
    obtain ⟨R,hr⟩ := ih
    obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le (show 2 ≤ k*9 by omega)
    refine ⟨R-MvPolynomial.C α*(x K^i*(P^u*Q^v)),?_⟩
    dsimp only
    rw [hr,hi,pow_add]
    ring

theorem correction (e : Expansion 2 3 Φ)
    (hj : localJac 18 27 P Q = MvPolynomial.C J*x K^38) :
    ∃ T, localJac 18 54 P (Φ 9 P Q) = x K^38*(MvPolynomial.C (2*J)*Q+x K^2*T) := by
  induction e with
  | base =>
    have hp := localJac_pow 18 18 P P 3
    have hq := localJac_pow 18 27 P Q 2
    rw [show localJac 18 18 P P = 0 by unfold localJac; ring] at hp
    norm_num [hj] at hp hq
    refine ⟨0,?_⟩
    rw [localJac_sub,hq,hp,map_mul,map_ofNat]
    ring
  | @sub F u v k _ hk he α ih =>
    obtain ⟨T,hT⟩ := ih
    have hv : 54 - ((u:ℤ)*18+v*27) = ↑(k*9:ℕ) := by omega
    have ha := localJac_correction (E := 18) (F := 27) (T := 54)
      (i := u) (j := v) rfl (by omega) P Q α
    rw [hv,Int.toNat_natCast,hj] at ha
    obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le (show 2 ≤ k*9 by omega)
    refine ⟨T-MvPolynomial.C α*(x K^i*(P^u*(MvPolynomial.C (v:K)*
      (Q^(v-1)*MvPolynomial.C J)))),?_⟩
    rw [localJac_sub,hT,ha,hi,pow_add]
    ring

theorem zoom_bound (h : zoom 3 2 P = x K^48*U) :
    Bound (inward 3 2) P (-48) ∧ focus 3 2 16 P = U := by
  have ht : Bound (inward 3 2) P (-48) := by
    intro d hd
    have hn : entry P (d 0) (d 1) ≠ 0 := by rw [entry,idx_eta];exact MvPolynomial.mem_support_iff.mp hd
    rw [← entry_zoom 3 (by decide : 0 < 2),h] at hn
    rw [wt_inward]
    by_contra! hh
    exact hn (entry_x_pow_mul (by omega) _ _)
  refine ⟨ht,mul_left_cancel₀ (pow_ne_zero 48 (show x K ≠ 0 from MvPolynomial.X_ne_zero 0)) ?_⟩
  exact (zoom_eq (a := 3) (b := 2) (m := 48) ht).symm.trans h

structure Witness (P Q W : Plane K) (f : K[X]) (Φ : ℕ → Plane K → Plane K → Plane K) : Prop where
  expansion : Expansion 2 3 Φ
  eqn : Φ 18 P Q = x K^76*W
  ne : border W ≠ 0
  law : Law 18 108 85 f 76 (border W)
  bound : Bound ordinary W 32

theorem Mothers.witness (h : Mothers P Q f J w) : ∃ W Φ, Witness P Q W f Φ := by
  obtain ⟨Φ,g,e,hg,hl⟩ := h.idx.witness
  obtain ⟨W,hW,rfl⟩ := hg.eq
  refine ⟨W,Φ,e,hW,hg.ne,hl,?_⟩
  have ht := expansion_bound e h.left_bound h.right_bound
  rw [hW] at ht
  rw [← show dir 1 1 = ordinary by funext i; simp [dir,ordinary]] at ht ⊢
  exact ht.unpad_dir

end J2.TwinFour
