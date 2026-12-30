module

public import HigherToposTheory.Chapter7.NisnevichBinaryDescent
public import Mathlib.CategoryTheory.Sites.MayerVietorisSquare

/-!
# Mayer–Vietoris squares with a nonmonic covering leg

For a binary cover with one monic leg, separatedness for the diagonal and
the other leg's overlap with the monic leg implies that compatibility on
the mutual pullback is sufficient for gluing. This connects the actual
binary descent calculation to Mathlib's Type-valued sheaf condition and
Mayer–Vietoris squares.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe v u w

namespace HigherToposTheory.NisnevichBinaryDescent

variable {C : Type u} [Category.{v} C] [HasPullbacks C]
  {U V X : C} (j : U ⟶ X) (p : V ⟶ X) (F : Cᵒᵖ ⥤ Type w)

/-- The family of two actual arrows into the base object. -/
abbrev binaryArrows (k : WalkingPair) : pairFunction U V k ⟶ X :=
  WalkingPair.casesOn k j p

/-- The original binary covering presieve. -/
abbrev binaryPresieve : Presieve X :=
  Presieve.ofArrows (pairFunction U V) (binaryArrows j p)

omit [HasPullbacks C] in
/-- Compatibility for the binary family in Mathlib is exactly the three
nonredundant matching conditions. -/
theorem compatible_iff_matching
    (a : (k : WalkingPair) → F.obj (op (pairFunction U V k))) :
    Presieve.Arrows.Compatible F (binaryArrows j p) a ↔
      Matching j p F (a WalkingPair.left) (a WalkingPair.right) := by
  constructor
  · intro h
    exact ⟨fun f g e ↦ h .left .left _ f g e,
      fun f g e ↦ h .left .right _ f g e, fun f g e ↦ h .right .right _ f g e⟩
  · intro h i k T f g e
    cases i <;> cases k
    · exact h.1 f g e
    · exact h.2.1 f g e
    · exact (h.2.1 g f e.symm).symm
    · exact h.2.2 f g e

omit [HasPullbacks C] in
/-- The binary gluing condition is the actual presieve sheaf condition. -/
theorem binarySheaf_iff_isSheafFor :
    BinarySheaf j p F ↔ (binaryPresieve j p).IsSheafFor F := by
  rw [Presieve.isSheafFor_arrows_iff]
  constructor
  · intro h x hx
    obtain ⟨t, ht, hu⟩ := h _ _ ((compatible_iff_matching j p F x).1 hx)
    refine ⟨t, fun i ↦ ?_, fun t' ht' ↦ hu t' ⟨ht' .left, ht' .right⟩⟩
    cases i
    · exact ht.1
    · exact ht.2
  · intro h x y hxy
    let a : (k : WalkingPair) → F.obj (op (pairFunction U V k)) :=
      fun k ↦ WalkingPair.casesOn k x y
    obtain ⟨t, ht, hu⟩ := h a ((compatible_iff_matching j p F a).2 hxy)
    refine ⟨t, ⟨ht .left, ht .right⟩, fun t' ht' ↦ hu t' ?_⟩
    rintro (_ | _)
    · exact ht'.1
    · exact ht'.2

/-- Ordinary separatedness for the actual diagonal and its pullback to the
monic part implies the joint-injectivity condition. -/
theorem diagonalSeparated_of_isSeparatedFor
    (h : (binaryPresieve (δ p) (sR j p)).IsSeparatedFor F) :
    DiagonalSeparated j p F := by
  intro a b e₁ e₂
  apply h.ext
  rintro T f ⟨i⟩
  cases i
  · exact e₁
  · exact e₂

variable (J : GrothendieckTopology C)

/-- The original restriction cone is limiting for a Type-valued sheaf when
both the binary covering family and the separating family cover. -/
noncomputable def sectionConeIsLimit_of_sheaf [Mono j]
    (hF : Presheaf.IsSheaf J F)
    (hCover : Sieve.ofTwoArrows j p ∈ J X)
    (hSeparate : Sieve.ofTwoArrows (δ p) (sR j p) ∈ J (R p)) :
    IsLimit (sectionCone j p F) :=
  sectionConeIsLimit j p F
    (diagonalSeparated_of_isSeparatedFor j p F
      (Presieve.isSeparatedFor_iff_generate.2 (hF.isSheafFor _ hSeparate).isSeparatedFor))
    ((binarySheaf_iff_isSheafFor j p F).2
      ((Presieve.isSheafFor_iff_generate _).2 (hF.isSheafFor _ hCover)))

/-- The canonical square on the actual pullback of the two covering legs. -/
noncomputable def coverSquare : Square C where
  f₁₂ := pullback.fst j p
  f₁₃ := pullback.snd j p
  f₂₄ := j
  f₃₄ := p
  fac := pullback.condition

/-- The original covering square is a pullback square. -/
theorem coverSquare_isPullback : (coverSquare j p).IsPullback :=
  IsPullback.of_hasPullback j p

/-- The mapped opposite square is the pullback of the actual restrictions. -/
theorem isPullback_coverSquare_op_map [Mono j]
    (hF : Presheaf.IsSheaf J F)
    (hCover : Sieve.ofTwoArrows j p ∈ J X)
    (hSeparate : Sieve.ofTwoArrows (δ p) (sR j p) ∈ J (R p)) :
    ((coverSquare j p).op.map F).IsPullback := by
  apply Square.IsPullback.mk
  exact sectionConeIsLimit_of_sheaf j p F J hF hCover hSeparate

/-- Construct the stock Mayer–Vietoris square from the original pullback.
The projection to `V` is the pullback of the monic leg `j`. -/
noncomputable def mayerVietorisSquare [HasWeakSheafify J (Type v)] [Mono j]
    (hCover : Sieve.ofTwoArrows j p ∈ J X)
    (hSeparate : Sieve.ofTwoArrows (δ p) (sR j p) ∈ J (R p)) :
    J.MayerVietorisSquare := by
  let : Mono (coverSquare j p).f₁₃ := inferInstanceAs (Mono (pullback.snd j p))
  exact GrothendieckTopology.MayerVietorisSquare.mk' (coverSquare j p)
    (fun F ↦ isPullback_coverSquare_op_map j p F.obj J F.2 hCover hSeparate)

@[simp]
theorem mayerVietorisSquare_toSquare [HasWeakSheafify J (Type v)] [Mono j]
    (hCover : Sieve.ofTwoArrows j p ∈ J X)
    (hSeparate : Sieve.ofTwoArrows (δ p) (sR j p) ∈ J (R p)) :
    (mayerVietorisSquare j p J hCover hSeparate).toSquare = coverSquare j p := rfl

section SuppliedSquare

variable (sq : Square C) (hsq : sq.IsPullback)
  [Mono sq.f₂₄]

include hsq in
/-- The actual square, with its originally supplied pullback corner, becomes a
pullback after applying a sheaf when the original legs cover and the diagonal
and open part of the self-overlap cover. -/
theorem isPullback_square_op_map_of_sheaf
    (hF : Presheaf.IsSheaf J F)
    (hCover : Sieve.ofTwoArrows sq.f₂₄ sq.f₃₄ ∈ J sq.X₄)
    (hSeparate : Sieve.ofTwoArrows (δ sq.f₃₄) (sR sq.f₂₄ sq.f₃₄) ∈ J (R sq.f₃₄)) :
    (sq.op.map F).IsPullback := by
  let t := PullbackCone.mk (pullback.fst sq.f₂₄ sq.f₃₄) (pullback.snd sq.f₂₄ sq.f₃₄)
    pullback.condition
  let k := hsq.isLimit.lift t
  have h₁ : k ≫ sq.f₁₂ = pullback.fst sq.f₂₄ sq.f₃₄ := hsq.isLimit.fac t WalkingCospan.left
  have h₂ : k ≫ sq.f₁₃ = pullback.snd sq.f₂₄ sq.f₃₄ := hsq.isLimit.fac t WalkingCospan.right
  let L := sectionConeIsLimit_of_sheaf sq.f₂₄ sq.f₃₄ F J hF hCover hSeparate
  let tCone (s : PullbackCone (F.map sq.f₁₂.op) (F.map sq.f₁₃.op)) :
      PullbackCone (F.map (pullback.fst sq.f₂₄ sq.f₃₄).op)
        (F.map (pullback.snd sq.f₂₄ sq.f₃₄).op) :=
    PullbackCone.mk s.fst s.snd (by
      rw [← h₁, ← h₂, op_comp, op_comp, Functor.map_comp, Functor.map_comp,
        ← Category.assoc, ← Category.assoc, s.condition])
  apply Square.IsPullback.mk
  refine PullbackCone.IsLimit.mk _ (fun s ↦ L.lift (tCone s)) ?_ ?_ ?_
  · intro s
    exact L.fac (tCone s) WalkingCospan.left
  · intro s
    exact L.fac (tCone s) WalkingCospan.right
  · intro s m hm₁ hm₂
    apply PullbackCone.IsLimit.hom_ext L
    · rw [L.fac (tCone s) WalkingCospan.left]
      exact hm₁
    · rw [L.fac (tCone s) WalkingCospan.right]
      exact hm₂

/-- The stock Mayer–Vietoris square on the given pullback square, using its
original projection to the nonmonic member of the cover. -/
noncomputable def mayerVietorisSquare_of_isPullback [HasWeakSheafify J (Type v)]
    (hCover : Sieve.ofTwoArrows sq.f₂₄ sq.f₃₄ ∈ J sq.X₄)
    (hSeparate : Sieve.ofTwoArrows (δ sq.f₃₄) (sR sq.f₂₄ sq.f₃₄) ∈ J (R sq.f₃₄)) :
    J.MayerVietorisSquare := by
  let : Mono sq.f₁₃ := hsq.mono_f₁₃
  exact GrothendieckTopology.MayerVietorisSquare.mk' sq
    (fun F ↦ isPullback_square_op_map_of_sheaf F.obj J sq hsq F.2 hCover hSeparate)

@[simp]
theorem mayerVietorisSquare_of_isPullback_toSquare [HasWeakSheafify J (Type v)]
    (hCover : Sieve.ofTwoArrows sq.f₂₄ sq.f₃₄ ∈ J sq.X₄)
    (hSeparate : Sieve.ofTwoArrows (δ sq.f₃₄) (sR sq.f₂₄ sq.f₃₄) ∈ J (R sq.f₃₄)) :
    (mayerVietorisSquare_of_isPullback J sq hsq hCover hSeparate).toSquare = sq := rfl

end SuppliedSquare

end HigherToposTheory.NisnevichBinaryDescent
