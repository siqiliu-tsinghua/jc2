module

public import J2.Triple.Upper
public import J2.Local.TurnJac

/-! # Reversing the triple chart -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.Triple

variable {K : Type*} [Field K] {P Q : Plane K} {α p q J : K} {m : ℕ}

def base (α : K) : Plane K := y K^4 + C α*y K^3

theorem turn_base (α : K) : turn 4 (base α) = 1+C α*y K := by
  have h₁ : turn 4 (y K^4) = 1 := by simpa using turn_term 4 0 4 (1:K)
  have h₂ : turn 4 (C α*y K^3) = C α*y K := by simpa using turn_term 4 0 3 α
  rw [base,map_add,h₁,h₂]

theorem border_base (α : K) : border (base α) = mother α := by
  simp [base,mother]
  ring

theorem base_bound (α : K) : Bound ordinary (base α) 4 :=
  ((bound_y _ ordinary).pow 4).add ((((bound_y _ ordinary).pow 3).C_mul α).mono (by decide))

theorem border_reversed (h : border P = Polynomial.C p*mother α^m) :
    border (turn (m*4) P) = Polynomial.C p*(1+Polynomial.C α*Polynomial.X)^m := by
  have he : border P = border (C p * base α^m) := by rw [map_mul,map_pow,border_C,border_base,h]
  rw [turn_border he,turn_C_mul,(base_bound α).turn_pow,turn_base]
  simp

theorem reverse_corner (h : border P = Polynomial.C p*mother α^m) (hp : p ≠ 0) (ha : α ≠ 0) :
    idx 0 m ∈ (turn (m*4) P).support ∧ (border (turn (m*4) P)).eval 0 ≠ 0 := by
  have he := border_reversed h
  have hd : (border (turn (m*4) P)).natDegree = m := by
    rw [he,Polynomial.natDegree_C_mul hp,Polynomial.natDegree_pow,add_comm,
      Polynomial.natDegree_add_one,Polynomial.natDegree_C_mul_X _ ha,mul_one]
  have hn : (border (turn (m*4) P)).eval 0 ≠ 0 := by simp [he,hp]
  have hm := Polynomial.leadingCoeff_ne_zero.mpr (show border (turn (m*4) P) ≠ 0 from
    fun hh => hn (by rw [hh,Polynomial.eval_zero]))
  refine ⟨mem_support_iff.mpr ?_,hn⟩
  rw [← border_coeff]
  rw [Polynomial.leadingCoeff,hd] at hm
  exact hm

theorem reversed_bound (hp : Bound ordinary P (m*4))
    (hl : Bound (inward 5 4) P (-(m*15 : ℤ))) :
    Level (dir 1 5) (turn (m*4) P) m := by
  intro d hd
  obtain ⟨n,hn,rfl⟩ := turn_hit hd
  have ht := hl n hn
  rw [wt_inward] at ht
  rw [wt_dir,idx_left,idx_right,dir_one,Int.toNat_of_nonneg (sub_nonneg.mpr (hp n hn)),
    wt_ordinary,degree_pair]
  omega

/-- At this weight there is at most one possible monomial. The coefficient
is allowed to vanish until the final comparison with the nonzero source. -/
structure Ridge (P : Plane K) (n : ℕ) : Prop where
  bound : Bound (dir 1 3) P ((n:ℤ)+3)
  shape : ∃ a : K, face (dir 1 3) ((n:ℤ)+3) P = C a*(x K^n*y K)

theorem ridge_of (n : ℕ)
    (h : ∀ d ∈ P.support, (d 0:ℤ)+d 1*3 ≤ n+3 ∧
      ((d 0:ℤ)+d 1*3 = n+3 → d 0 = n ∧ d 1 = 1)) : Ridge P n := by
  constructor
  · intro d hd
    rw [wt_dir,mul_one]; exact (h d hd).1
  · by_cases hz : face (dir 1 3) ((n:ℤ)+3) P = 0
    · exact ⟨0,by rw [hz,map_zero,zero_mul]⟩
    have hm : MonoAt (face (dir 1 3) ((n:ℤ)+3) P) n 1 := by
      apply monoAt_of_unique hz
      intro d hd
      obtain ⟨hd,he⟩ := mem_face_iff.mp hd
      rw [wt_dir,mul_one] at he
      obtain ⟨h₀,h₁⟩ := (h _ hd).2 he
      exact exp_ext (by rw [h₀,idx_left]) (by rw [h₁,idx_right])
    obtain ⟨a,_,he⟩ := hm
    exact ⟨a,by rwa [pow_one] at he⟩

structure Frame (P Q : Plane K) (J : K) : Prop where
  jn : J ≠ 0
  source : localJac 12 16 P Q = C J * (x K^25 * y K)
  highP : Level (dir 1 5) P 3
  highQ : Level (dir 1 5) Q 4
  first : idx 0 3 ∈ P.support
  second : idx 0 4 ∈ Q.support
  left : (border P).eval 0 ≠ 0
  p : Ridge P 10
  q : Ridge Q 15

theorem Pair.frame (h : Pair P Q α p q J) (hp : Bound ordinary P 12)
    (hq : Bound ordinary Q 16) : Frame (turn 12 P) (turn 16 Q) (-J) := by
  obtain ⟨h₁,h₂⟩ := reverse_corner h.first h.pn h.an
  have h₃ := (reverse_corner h.second h.qn h.an).1
  norm_num only [Nat.cast_ofNat] at h₁ h₂ h₃
  refine ⟨neg_ne_zero.mpr h.jn,turn_source hp hq h.equation (by decide),
    reversed_bound (m := 3) hp h.lowP,reversed_bound (m := 4) hq h.lowQ,h₁,
    h₃,h₂,ridge_of _ ?_,ridge_of _ ?_⟩
  · intro d hd
    obtain ⟨n,hn,rfl⟩ := turn_hit hd
    have ht := h.lowP n hn
    rw [wt_inward] at ht
    rw [idx_left,idx_right,Int.toNat_of_nonneg (sub_nonneg.mpr (hp n hn)),wt_ordinary,degree_pair]
    omega
  · intro d hd
    obtain ⟨n,hn,rfl⟩ := turn_hit hd
    have ht := h.lowQ n hn
    rw [wt_inward] at ht
    rw [idx_left,idx_right,Int.toNat_of_nonneg (sub_nonneg.mpr (hq n hn)),wt_ordinary,degree_pair]
    omega

end J2.Triple
