module

public import J2.CubicPrime.Minor
public import J2.Path.SingleOrbit
public import J2.Cover.Full
import J2.Path.Apply
import J2.Cluster.Forced

/-! # A single tenfold or sixteenfold point and its reflected third minor -/

@[expose] public section
noncomputable section
namespace J2.CubicPrime
open Polynomial Residue Poles Minors Hankel

variable {K : Type*} [Field K] {P Q R U V H G T : Plane K} {f g : K[X]}
    {z w x₀ J v : K} {a i j k l N D c B p γ : ℕ} {M : ℕ → K[X]}

theorem focus [CharZero K] [IsAlgClosed K] {m n u : ℕ}
    (h : Branch P Q H z m 3 4 n B u 1 D c k)
    (hγ : γ = u+1) (he : D+1*m = B*γ) (h₀ : D < c*(l+1))
    (hc : ((Sieve.Edge.mk n B u 1 D c k).corners 3 4).all (fun t =>
      decide (t.2.sum < k+k) && t.2.all fun i => decide (i ≤ l ∨ i = k)) = true) :
    ∃ U V R : Plane K, ∃ f J, Data 3 4 D c B γ U V R f J ∧ f.rootMultiplicity 0 = k ∧
      ∀ t : K, t ≠ 0 → f.rootMultiplicity t ≤ l := by
  obtain ⟨hz,hl⟩ := h.single_orbit h₀ hc
  obtain ⟨U,V,R,J,g,_,_⟩ := Cover.full h hγ he
  refine ⟨_,_,_,_,_,g.translate (z^u),?_,?_⟩
  · rw [order_comp g.monic.ne_zero (by rw [derivative_add,derivative_X,derivative_C]; simp),
      eval_add,eval_X,eval_C,zero_add,hz]
  intro t ht
  rw [order_comp g.monic.ne_zero (by rw [derivative_add,derivative_X,derivative_C]; simp),
    eval_add,eval_X,eval_C]
  exact hl _ (by simpa)

variable [CharZero K] [IsAlgClosed K]

theorem ten (h : Data 3 4 14 6 14 8 P Q R f J) (h0 : f.rootMultiplicity 0 = 10)
    (hl : ∀ t : K, t ≠ 0 → f.rootMultiplicity t ≤ 2) : False := by
  have hp : Cluster.Parent (center 0 P) 3 14 2 :=
    Cluster.index (D := 14) (l := [10]) h.monic.ne_zero (by decide : 0 < 3)
      one_ne_zero 0 (by rw [border_center,h.first,pow_comp,map_one,one_mul])
      (by simp only [List.mem_singleton]; rintro _ rfl; exact ⟨_,h0⟩)
  obtain ⟨U,V,path,hc,t⟩ := (h.toFace.chart h0 (by decide)).forced_grid hp
    (grid_one _) (grid_one _) (by decide +kernel) (by decide : Nat.Coprime 4 3) rfl
  have ht : Residue.Table P Q R 42 56 8 := h.table
  choose T hT using MomentOrder.moment_table ht (by decide) (by decide)
  have hm : Minors.Table P Q P 42 256 2 (forward T 42) := forward_table hT
  have hn := minor (.inl ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩) both23 h.toFace h0 hl hm
    (by simpa [center] using path) hc t
  have hs : Source (invert 8 42 P) (invert 8 56 Q) 294 392 2 :=
    ht.source h.source (by decide) (by decide) (by decide)
  exact hn (Minors.ceiling ht hT (by decide) (k := 120) (by decide)
    (MomentOrder.ratio_of_source hs) (by decide)
    (I := (Fin.val : Fin 3 → ℕ)) (J := Fin.val) (d := 2)
    (fun r => by omega) (fun s => by omega)
    (i := 52) (j := 356) (by simp [Fin.sum_univ_succ]) (by decide))

theorem sixteen (hb : Both K 16 37) (h : Data 3 4 11 3 22 5 P Q R f J)
    (h0 : f.rootMultiplicity 0 = 16) (hl : ∀ t : K, t ≠ 0 → f.rootMultiplicity t ≤ 3) :
    False := by
  obtain ⟨U,V,path,hc,t⟩ := (h.toFace.at_zero h0 (by decide)).forced
    (by decide +kernel) (by decide : Nat.Coprime 2 3) rfl
  have ht : Residue.Table P Q R 66 88 5 := h.table
  choose T hT using MomentOrder.moment_table ht (by decide) (by decide)
  have hm : Minors.Table P Q P 66 256 2 (forward T 66) := forward_table hT
  have hn := minor (.inr ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩) hb h.toFace h0 hl hm path hc t
  have hs : Source (invert 5 66 P) (invert 5 88 Q) 297 396 2 :=
    ht.source h.source (by decide) (by decide) (by decide)
  exact hn (Minors.ceiling ht hT (by decide) (k := 115) (by decide)
    (MomentOrder.ratio_of_source hs) (by decide)
    (I := (Fin.val : Fin 3 → ℕ)) (J := Fin.val) (d := 2)
    (fun r => by omega) (fun s => by omega)
    (i := 38) (j := 337) (by simp [Fin.sum_univ_succ]) (by decide))

end J2.CubicPrime
