module

public import J2.Residue.Sharp
public import J2.Moment.Read

/-! # A lower order bound for the source suffices for the residue inequality

Transposition introduces a nonconstant factor in the Jacobian. The
induction needs divisibility in the parameter, including after each
recentering. This version retains polynomial factors throughout.
-/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.Moment
open Residue

variable {K : Type*} [Field K] {P Q B R : Plane K}
  {E F i k N a b m : ℕ} {c : ℤ}

def Order (P Q : Plane K) (E F : ℕ) (c : ℤ) :=
  x K^((E:ℤ)+F-c).toNat ∣ localJac E F P Q

def Power (P Q : Plane K) (E F : ℕ) (c : ℤ) :=
  ∃ (U : Plane K) (d p : ℕ), U^p ∣ Q ∧ F = d*p ∧ Order P U E d c

theorem Order.power (h : Order P Q E F c) (p : ℕ) : Power P (Q^p) E (F*p) c :=
  ⟨Q,F,p,dvd_refl _,rfl,h⟩

theorem Order.map (h : Order P Q E F c) (V : Plane K) :
    Order (subst (x K) V P) (subst (x K) V Q) E F c := by
  obtain ⟨L,hL⟩ := h
  rw [Order,localJac_subst_y,hL,map_mul,map_pow,subst_x,mul_assoc]
  exact dvd_mul_right _ _

theorem Order.change (h : Order P Q E F c) (_hc : c ≤ E) (hle : a*k ≤ b*E)
    (hp : Bound (inward a b) P (-((a:ℤ)*k))) :
    Order (reindex (inward a b) (-((a:ℤ)*k)) 1 P) (zoom a b Q)
      (b*E-a*k) (b*F) (b*c-a) := by
  obtain ⟨L,hL⟩ := h
  have he := reindex_inward hp (nonpos Q a b) E F
  rw [add_zero,← sub_eq_add_neg,hL] at he
  rw [Order,zoom_zero,Nat.cast_sub hle,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,he]
  apply x_pow_dvd
  intro d hd
  obtain ⟨v,hv,rfl⟩ := reindex_hit hd
  have hs : (b:Plane K)*(x K^((E:ℤ)+F-c).toNat*L) = x K^((E:ℤ)+F-c).toNat*((b:Plane K)*L) :=
    by ring
  rw [Int.cast_natCast,hs] at hv
  have hv' : (E:ℤ)+F-c ≤ v 0 := by
    by_contra! hn
    have he := entry_x_pow_mul (show v 0 < ((E:ℤ)+F-c).toNat by omega) ((b:Plane K)*L) (v 1)
    rw [entry,idx_eta] at he
    exact mem_support_iff.mp hv he
  rw [idx_left,wt_inward]
  apply Int.toNat_le_toNat
  linear_combination mul_le_mul_of_nonneg_left hv' (Int.natCast_nonneg b) +
    mul_nonneg (Int.natCast_nonneg a) (Int.natCast_nonneg (v 1))

theorem Power.centered (h : Power P Q E F c) (z : K) :
    Power (center z P) (center z Q) E F c := by
  obtain ⟨U,d,p,hd,rfl,hs⟩ := h
  refine ⟨_,_,p,?_,rfl,hs.map _⟩
  simpa only [map_pow,center] using map_dvd (center z) hd

theorem Power.change (h : Power P Q E F c) (hc : c ≤ E) (hle : a*k ≤ b*E)
    (hp : Bound (inward a b) P (-((a:ℤ)*k))) :
    Power (reindex (inward a b) (-((a:ℤ)*k)) 1 P) (zoom a b Q)
      (b*E-a*k) (b*F) (b*c-a) := by
  obtain ⟨U,d,p,hd,rfl,hs⟩ := h
  refine ⟨_,_,p,?_,(mul_assoc _ _ _).symm,hs.change hc hle hp⟩
  simpa only [map_pow] using map_dvd (zoom a b) hd

theorem Order.regular [CharZero K] (h : Order P Q 0 F c) (hc : c ≤ 0)
    (hp : 0 < (border P).natDegree) : x K^F ∣ Q :=
  numerator hp ((pow_dvd_pow _ (by omega : F ≤ ((↑(0:ℕ):ℤ)+F-c).toNat)).trans h)

theorem Power.regular [CharZero K] (h : Power P Q 0 F c) (hc : c ≤ 0)
    (hp : 0 < (border P).natDegree) : x K^F ∣ Q := by
  obtain ⟨U,G,p,hd,rfl,hs⟩ := h
  rw [pow_mul]
  exact (pow_dvd_pow_of_dvd (hs.regular hc hp) _).trans hd

end J2.Moment
