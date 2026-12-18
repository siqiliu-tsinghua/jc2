module

public import J2.Seven360.Double.Central
public import J2.Seven360.Double.Normalize

/-! # The finite and central data of a common polynomial table -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

namespace Double

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W Z : Plane K} {z a J r ε : K} {f M A B D E : K[X]}
    {b i j k l m n d : ℕ} {s : Finset K}

variable {w : K} {L' : ℕ → K[X]}


open Minors Hankel

variable {W Y : ℕ → K[X]} {F : K[X]} {u v : ℕ → K} {β b : K}

structure Global (F : K[X]) (Y : ℕ → K[X]) (z w : K) (u v : ℕ → K) (β b : K) : Prop where
  degree : F.natDegree = 2
  zero : F.eval 0 ≠ 0
  point : F.eval β = 0
  away : β ≠ 0
  distinct : z ≠ w
  left : Tone u
  right : Tone v
  bound : ∀ j ≤ 12, (Y j).natDegree ≤ limit j
  base : Y 0 = 0
  raw : ∀ j ≤ 12, At 4 (Y j) (F.eval 0^pole j*major z w u v j 0)
  shifted : w = -z → ∀ j k : ℕ, j+2*k ≤ 12 →
    At (4+k/2) (central F (z^2) Y j k) (F.eval 0^pole (j+2*k)*major z w u v j k)
  outer : PoleRows b (fun j => (Y j).eval β)

theorem early (h : Sites 20 P Q f J {z,w} M) (hz : z ≠ w)
    (t : Minors.Table P Q T 40 n 6 L') (hn : 92 ≤ n) (c : Grid P Q Z {z,w})
    (hj : j ≤ 12) :
    At 4 (L' j) (major z w (signal {z,w} Z z) (signal {z,w} Z w) j 0) := by
  have hu : Read P (vertical (X^j*nodes {z,w}^0)*Q) T 40 n (L' j) := by simpa using t _ hj
  exact weighted h c hz hn (by decide) hu

theorem joint (h : Sites 20 P Q f J {z,w} M) (hz : z ≠ w)
    (t : Minors.Table P Q T 40 n 6 L') (hn : 92 ≤ n) (c : Grid P Q Z {z,w})
    (he : w = -z) (hj : j+2*k ≤ 12) (hk : k ≤ 6) :
    At (4+k/2) (paired (z^2) L' j k)
      (major z w (signal {z,w} Z z) (signal {z,w} Z w) j k) := by
  have hu := pairing (c := z^2) t hj
  rw [show X^2-C (z^2) = nodes {z,w} by
    simp [nodes,hz]
    rw [he,map_neg];ring] at hu
  exact weighted h c hz hn hk hu

theorem global_data (h : Prepared P Q f M J z w s A D L' W)
    (ht : Minors.Table P Q T 40 n 6 Y) (hn : 92 ≤ n)
    {B : ℕ → K[X]} (hh : ∀ i ≤ 12, X^8 ∣ B i-nodes s^pole i*Y i)
    (hb : ∀ j ≤ 12, (B j).natDegree ≤ limit j) (h₀ : B 0 = 0)
    (hw : ∀ j ≤ 12, W j*nodes s^pole j = B j*D) :
    ∃ u v β b, Global (nodes s) B z w u v β b := by
  obtain ⟨Z,c⟩ := h.sites.clear
  obtain ⟨β,hβ⟩ := Finset.card_pos.mp (by rw [h.tw];decide : 0 < s.card)
  obtain ⟨b,ho⟩ := h.finite.point hβ hw
  refine ⟨_,_,β,b,(nodes_degree _).trans h.tw,nodes_eval h.off,
    by rw [nodes_split hβ];simp,fun he => h.off (he ▸ hβ),h.distinct,
    tone c h.sites (by simp : z ∈ ({z,w} : Finset K)),
    tone c h.sites (by simp : w ∈ ({z,w} : Finset K)),hb,h₀,?_,?_,ho⟩
  · intro j hj
    have hg := combine (index_zero (nodes s^pole j)) (early h.sites h.distinct ht hn c hj)
    rw [Nat.zero_add,eval_pow] at hg
    exact hg.congr (hh _ hj) (by decide)
  intro he j k hj
  exact central_order hh (fun _ _ he' hl => joint h.sites h.distinct ht hn c he he' hl) hj

end Double

end J2.Seven360
