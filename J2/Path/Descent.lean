module

public import J2.Path.Chain

/-! # From any chosen heavy centre to its crossing, retaining the intervening faces -/

@[expose] public section
noncomputable section
namespace J2
open Sieve

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q : Plane K} {g r s M B u v A : ℕ}

theorem Rising.route (h : Rising P r M B u v) (hk : MinBad P Q)
    (hd : DegreeData P.totalDegree Q.totalDegree g r s) (hc : u.Coprime v)
    (ha : B < M) (hg : M+B ≤ g) :
    ∃ (H : Plane K) (z : K) (m b i j D c k d : ℕ) (sides : List (Vertex × List ℕ)),
      Branch P Q H z g r s m b i j D c k ∧ 0 < d ∧ Inherited P r u v d ∧
        RouteProof P Q r s g (Edge.mk m b i j D c k).vertex ⟨M,B,u,v,d⟩ sides := by
  induction B using Nat.strong_induction_on generalizing M u v with
  | h B ih =>
    obtain ⟨p,q,l,hs⟩ := h.segment hc hk hd
    rcases le_or_gt p q with hp|hp
    · have hm := mixed_left_mem (homogeneous_face _ _ _) h.up hs.bottom
        ((mixed_scaled r p q u v).trans (congrArg ((r:ℤ)*·) hs.level))
      have hh : Crossing P r M B u v :=
        ⟨h,ha,_,hm,by simpa using Nat.mul_le_mul_left r hp⟩
      obtain ⟨H,z,D,c,k,hb⟩ := hh.branch hk hd hg hc
      exact ⟨H,z,M,B,u,v,D,c,k,_,[],hb,denominator_pos hb.edge.dp,hb.inherit_step,.refl _⟩
    obtain ⟨i,j,hc',h',hv⟩ := hs.previous hk hd.left_pos (Nat.zero_lt_of_lt hp)
    obtain ⟨H,z,m,b,i',j',D,c,k,d,sides,hb,hpos,hold,path⟩ :=
      ih q hs.low h' hc' hp (by have := hs.low; have := hs.left; omega)
    obtain ⟨T,ht⟩ := hs.positive hk hd ha
    obtain ⟨_,L,κ,ho⟩ := ht.positions
    have hi : 0 < i := by exact_mod_cast h'.up
    have he := h.inherit_step hk hd.left_pos ha ht.weight ht.dp
    exact ⟨H,z,m,b,i',j',D,c,k,_,_,hb,Nat.lcm_pos hpos (denominator_pos ht.dp),
      hold.join hi hv he,path.snoc (.step ht hold hpos hv ho)⟩

theorem Centered.route (h : Centered P Q r s A B M) :
    ∃ (H : Plane K) (z : K) (m b i j D c k u v d : ℕ) (sides : List (Vertex × List ℕ)),
      Branch P Q H z (A+B) r s m b i j D c k ∧ 0 < v ∧ 0 < d ∧ Inherited P r u v d ∧
        RouteProof P Q r s (A+B) (Edge.mk m b i j D c k).vertex ⟨M,B,u,v,d⟩ sides := by
  obtain ⟨_,_,hr⟩ := h.rising
  obtain ⟨u,v,hc,hs⟩ := Opposite.primitive hr
  obtain ⟨H,z,m,b,i,j,D,c,k,d,sides,hb,hpos,hold,path⟩ :=
    hs.route h.minimal h.data hc h.heavy (Nat.add_le_add_right h.le B)
  exact ⟨H,z,m,b,i,j,D,c,k,u,v,d,sides,hb,by exact_mod_cast hs.vp,hpos,hold,path⟩

end J2
