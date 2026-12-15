module

public import J2.Octic.Orders
public import J2.Residue.Directional

/-! # Reversing the divided octic and reading the degree bounds -/

@[expose] public section
noncomputable section
namespace J2.Octic
open Polynomial

variable {K : Type*} [Field K] {P Q S : Plane K} {z : K}
  {a b c d e l s w : Polynomial K}

abbrev rev (n : ℤ) (P : Plane K) := reindex (dir 1 2) n 1 P

theorem turn_power (n k : ℕ) :
    rev n (x K^k) = x K^(n-k) := by
  simpa [rev,dir_zero,Int.toNat_sub] using
    reindex_xy (dir 1 2) n k 0 (1:K)

theorem turn_y (n : ℕ) :
    rev n (y K) = x K^(n-2)*y K := by
  simpa [rev,show ((n:ℤ)-2).toNat = n-2 by omega] using
    reindex_xy (dir 1 2) n 0 1 (1:K)

theorem reverse {m n : ℕ} (hd : a.natDegree ≤ n) (ha : X^m ∣ a) :
    ∃ A : Polynomial K, A.natDegree ≤ n-m ∧ rev n (along a) = along A := by
  have hh := along_degree hd 2
  have hx : x K^m ∣ along a := by simpa using map_dvd along ha
  obtain ⟨A,he⟩ := (reindex_y (w := dir 1 2) n (along_bound a)).of_along
  refine ⟨A,?_,he⟩
  have hb : Bound (dir 1 2) (along A) (↑(n-m:ℕ)) := by
    rw [← he]
    intro i hi
    obtain ⟨j,hj,rfl⟩ := reindex_hit hi
    have hl := x_order_le hx hj
    rw [wt_dir,idx_left,idx_right,Int.toNat_of_nonneg (sub_nonneg.mpr (hh _ hj)),wt_dir]
    omega
  have := hb.slice_degree (n := n-m) (j := 0) (by omega)
  simpa [slice_along] using this

theorem Division.reflect (g : Division P S a b c d e) (hs : Bound (dir 1 2) S 4)
    (hb : X^4 ∣ b) (hc : X^7 ∣ c) (hd : X^2 ∣ d) (he : X^4 ∣ e) :
    ∃ A B D E F : Polynomial K, A.natDegree ≤ 1 ∧ B.natDegree ≤ 1 ∧
      D.natDegree ≤ 1 ∧ E.natDegree ≤ 3 ∧ F.natDegree ≤ 2 ∧
      rev 16 P = (rev 4 S)^4 + tail (rev 4 S) A B F D E := by
  obtain ⟨A,da,ha⟩ := reverse g.da (by simp : X^0 ∣ a)
  obtain ⟨B,db,hb'⟩ := reverse g.db hb
  obtain ⟨D,dd,hd'⟩ := reverse g.dd hd
  obtain ⟨E,de,he'⟩ := reverse g.de he
  obtain ⟨F,df,hf⟩ := reverse g.dc hc
  refine ⟨A,B,D,E,F,da,db,dd,de,df,?_⟩
  have hy : Bound (dir 1 2) (y K) 2 := bound_y _ _
  have ha₁ := along_degree g.da 2
  have hb₁ := along_degree g.db 2
  have hd₁ := along_degree g.dd 2
  have he₁ := along_degree g.de 2
  have hf₁ := along_degree g.dc 2
  have hl : Bound (dir 1 2) (along b + along d*y K) 5 := hb₁.add (hd₁.mul hy)
  have ht : Bound (dir 1 2) (tail S a b c d e) 9 :=
    (((ha₁.mul (hs.pow 2)).add (hl.mul hs)).add hf₁).add (he₁.mul hy)
  have hx : Bound (dir 1 2) (x K^7) 7 := (bound_x _ _).pow 7
  have ht' : rev 16 (x K^7 * tail S a b c d e) = rev 9 (tail S a b c d e) := by
    have hh := hx.reindex_mul ht 1
    have h₀ : rev 7 (x K^7) = 1 := (turn_power 7 7).trans (by simp)
    exact hh.trans (by rw [show reindex (dir 1 2) 7 1 (x K^7) = 1 from h₀,one_mul])
  have hy' : rev 2 (y K) = y K := (turn_y 2).trans (by simp)
  rw [g.eq,show rev 16 (S^4 + x K^7 * tail S a b c d e) =
    rev 16 (S^4) + rev 16 (x K^7 * tail S a b c d e) from map_add _ _ _,ht']
  have p : rev 16 (S^4) = (rev 4 S)^4 := hs.reindex_pow _ 4
  rw [p,tail,tail]
  have t₁ : rev 9 (along a * S^2) = along A * rev 4 S^2 := by
    exact (ha₁.reindex_mul (hs.pow 2) 1).trans (congrArg₂ (· * ·) ha (hs.reindex_pow _ 2))
  have t₂ : rev 9 ((along b + along d*y K)*S) = (along B + along D*y K)*rev 4 S := by
    refine (hl.reindex_mul hs 1).trans (congrArg₂ (· * ·) ?_ rfl)
    rw [map_add]
    exact congrArg₂ (· + ·) hb' ((hd₁.reindex_mul hy 1).trans (congrArg₂ (· * ·) hd' hy'))
  have t₃ : rev 9 (along e*y K) = along E*y K :=
    (he₁.reindex_mul hy 1).trans (congrArg₂ (· * ·) he' hy')
  unfold rev at *
  rw [map_add,map_add,map_add,t₁,t₂,t₃]
  exact congrArg (fun W => _ + (_ + W + _)) hf

end J2.Octic
