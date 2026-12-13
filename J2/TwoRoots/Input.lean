module

public import J2.TwoRoots.Column

/-! # Two simultaneous bounds at the direct 4/3 terminal slope -/

@[expose] public section
noncomputable section
namespace J2.TwoRoots
open MvPolynomial Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q H : Plane K} {z : K} {g M D k q : ℕ}

def Step (D : ℕ) : Prop :=
  ∀ i : ℕ, ((↑(2*D:ℕ)):ℤ) ∣ (↑(3*D:ℕ):ℤ)*i → ((↑(2*D:ℕ)):ℤ) ∣ (3:ℤ)*i → 2*D ∣ i

theorem input (h : Branch P Q H z g 2 3 M D 4 1 D 3 k)
    (hd : D+1 = 4*q) (hk : k+1 = 3*q) (hg : g = 4*D)
    (hs : Step D) (hc : Sieve.children 2 3 D 3 k (Sieve.survives 2 3 k) = false) :
    ∃ (s : Coords K) (F G : Plane K) (J : K), J ≠ 0 ∧
      F = s.pulled (2*D) P ∧ G = s.pulled (3*D) Q ∧ Band F (2*D) (2*k) ∧
      Band G (3*D) (3*k) ∧ jac (rev (2*D) F) (rev (3*D) G) = C J*x K^1 := by
  obtain ⟨A,B,hm,ht,hp,hq,hdeg⟩ := h.column_input (γ := 5) rfl (by omega)
  obtain ⟨U,V,path,h',t⟩ := ht.forced (a := 4) (b := 3) hc (by decide) (by omega)
  have hu : Level (dir 1 5) U (2*D) :=
    (path.bounds (w := dir 1 5) (by intro i _ hi; rw [dir_zero,dir_one]; omega) hp hq).1
  have hf := h'.first
  have hv := h'.second
  have hn : (border U).natDegree = 2*D := path.border_eq.1 ▸ hdeg
  obtain ⟨J,hJ,hj⟩ := h'.equation
  have h₁ : Upper (2*D) (3*D) 1 3 U V (border U) (border V) J := by
    refine ⟨rfl,rfl,hf.ne,hv.ne,by omega,by decide,hn,?_,by decide,by omega,?_,hJ,?_⟩
    · apply not_full_of_order hf.ne (z := 0)
      · rw [row_order_zero,hf.ord]; omega
      · rw [row_order_zero,hf.ord,hn]; omega
    · simpa [Step] using hs
    · simpa only [mul_one,add_mul] using hj
  have hm' := hm.path path
  obtain ⟨F,G,⟨p,hn',he,hg'⟩,hr,hb,hc',hh,hi⟩ := h₁.lower_preserving
    (Moved _ _) (fun z hi H => H.shift z (by omega)) hm' (by decide) hu
    (by intro i hi; rw [inward_zero,inward_one]; omega) t.first t.second
  obtain ⟨s,hshift⟩ := Coords.choose p hn'
  rw [hshift] at he hg'
  have h₂ := hr.equation
  simp only [Level,dir_one,Nat.cast_one,mul_one] at hh hi h₂
  refine ⟨s,F,G,J,hr.jn,he,hg',⟨hh,hb,?_,?_⟩,⟨hi,hc',?_,?_⟩,?_⟩
  · rw [hr.first]; exact hf.ne
  · rw [hr.first]; exact hf.ord
  · rw [hr.second]; exact hv.ne
  · rw [hr.second]; exact hv.ord
  · exact reverse_source hh hi h₂ (by omega)

end J2.TwoRoots
