module

public import J2.Poles.Cap

/-! # A surviving residue at index F−E at arbitrary height -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.Poles
open Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q R : Plane K} {m n E G H γ d i l : ℕ} {c : ℤ} {w : Weight}

structure OuterWitness (P : Plane K) (m E γ : ℕ) : Prop extends OuterOrders P m E where
  scale : 0 < γ
  witness : ∀ ⦃w : Weight⦄, 0 < w 0 → 0 < w 1 → w 0*E < m*w 1 → w 1 ≤ γ*w 0 → Level w P m →
    ∃ (z : K) (k : ℕ), 0 < k ∧ k ≤ m ∧ E ∣ k ∧
      (faceCol w (m*w 1) P).rootMultiplicity z = k ∧
      (m:ℤ)*w 1-E*w 0 ≤ w 1*k ∧
      (w 1*k = (m:ℤ)*w 1-E*w 0 →
        Bound (inward 1 1) (center z (reindex w (m*w 1) 1 P)) (-(k:ℤ)))

theorem OuterOrders.detect (h : OuterOrders P m E) (hm : 0 < m) (ht : Table P Q R m n γ) (hγ : 0 < γ)
    (hj : PowerSource (invert γ m P) (invert γ n Q) G H c)
    (hc : c*m ≤ G) (hr : entry R i (m-1) ≠ 0) (hd : i+d+(m-1)*γ = n*γ)
    (he : G+E = m*γ) (hh : G+d = H+γ) : OuterWitness P m E γ := by
  refine ⟨h,hγ,?_⟩
  intro w hx hy hpos hu hp
  let a := (w 1).toNat
  let b := (w 0).toNat
  let u := (γ*w 0-w 1).toNat
  have ha : (a:ℤ) = w 1 := Int.toNat_of_nonneg (by omega)
  have hb : (b:ℤ) = w 0 := Int.toNat_of_nonneg hx.le
  have hu' : (u:ℤ) = γ*w 0-w 1 := Int.toNat_of_nonneg (by omega)
  have he' : dir (b:ℤ) (a:ℤ) = w := by
    rw [ha,hb]
    funext j; fin_cases j <;> rfl
  have h₁ : (b:ℤ)*G-u*m = (m:ℤ)*w 1-E*w 0 := by
    have h₀ : (G:ℤ)+E = m*γ := by exact_mod_cast he
    rw [hb,hu']
    linear_combination w 0*h₀
  have h₂ : u*m < b*G := by
    rw [← Nat.cast_lt (α := ℤ)]; push_cast
    rw [mul_comm (w 0)] at hpos
    omega
  have h₃ : u+a = b*γ := by
    rw [← Nat.cast_inj (R := ℤ),Nat.cast_add,Nat.cast_mul,hb,ha,hu']; ring
  obtain ⟨z,k,hk,hk',hz,hb',hsharp⟩ := ht.power_witness hm hj hc hr hd
    (show 0 < b by omega) (a := a) (by rw [he']; exact hp) h₃ h₂
  rw [he',ha] at hz hsharp
  have h₄ : (↑(b*G-u*m:ℕ):ℤ)+↑(b*d+u*(m-1):ℕ)-↑(b*H:ℕ) = w 1 := by
    have hh' : (G:ℤ)+d = H+γ := by exact_mod_cast hh
    rw [Nat.cast_sub h₂.le,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,
      Nat.cast_mul,Nat.cast_sub hm,Nat.cast_one,hb,hu']
    linear_combination w 0*hh'
  have h₅ : (↑(b*G-u*m:ℕ):ℤ) = (m:ℤ)*w 1-E*w 0 := by
    rw [Nat.cast_sub h₂.le,Nat.cast_mul,Nat.cast_mul,h₁]
  rw [h₄,h₅] at hb' hsharp
  refine ⟨z,k,hk,hk',?_,hz,hb',hsharp⟩
  have hdv := h.orders (by omega) hx.ne' hpos (top_of_mem hp h.vertex (by simp [wt_idx])) z
  rwa [hz] at hdv

structure Diagonal (P : Plane K) (m E γ : ℕ) : Prop extends Sector P m E where
  test : OuterWitness P m E γ

theorem Sector.diagonal (h : Sector P m E) (ht : Table P Q R m n γ) (hγ : 0 < γ)
    (hj : PowerSource (invert γ m P) (invert γ n Q) G H c)
    (hc : c*m ≤ G) (hr : entry R i (m-1) ≠ 0) (hd : i+d+(m-1)*γ = n*γ)
    (he : G+E = m*γ) (hh : G+d = H+γ) : Diagonal P m E γ := by
  exact ⟨h,h.outer.detect (by have := h.triple; have := h.ep; omega) ht hγ hj hc hr hd he hh⟩

omit [CharZero K] [IsAlgClosed K] in
theorem Diagonal.witness (h : Diagonal P m E γ) : ∀ ⦃w : Weight⦄, 0 < w 0 → w 0 < 3*w 1 → w 1 ≤ γ*w 0 → Level w P m →
    ∃ (z : K) (k : ℕ), (k = E ∨ k = 2*E ∨ k = m) ∧
      (faceCol w (m*w 1) P).rootMultiplicity z = k ∧
      (m:ℤ)*w 1-E*w 0 ≤ w 1*k ∧
      (w 1*k = (m:ℤ)*w 1-E*w 0 →
        Bound (inward 1 1) (center z (reindex w (m*w 1) 1 P)) (-(k:ℤ))) := by
  intro w hx hw hu hp
  have hE := h.ep
  have ht' := h.triple
  have hpos : w 0*E < m*w 1 := by
    rw [ht',Nat.cast_mul,Nat.cast_ofNat]
    linear_combination (E:ℤ)*hw
  obtain ⟨z,k,hk,hk',hdv,hz,hb',hsharp⟩ :=
    h.test.witness hx (by omega) hpos hu hp
  refine ⟨z,k,?_,hz,hb',hsharp⟩
  obtain ⟨r,hr⟩ := hdv
  have hl : r ≤ 3 := Nat.le_of_mul_le_mul_left
    (show E*r ≤ E*3 by rw [← hr,mul_comm E,← ht']; exact hk') hE
  rw [hr,mul_comm E] at hk ⊢
  interval_cases r
  · simp at hk
  · simp
  · exact .inr (.inl rfl)
  · exact .inr (.inr ht'.symm)

end J2.Poles
