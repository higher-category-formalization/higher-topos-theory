module

import HigherToposTheory

open CategoryTheory CategoryTheory.Limits Opposite
open HigherToposTheory.NisnevichBinaryDescent

universe v u w

example : List Lean.Name :=
  [``restrict, ``restrict_comp, ``restrict_id, ``W, ``R, ``r₁, ``r₂, ``δ, ``S, ``sU, ``sR,
    ``DiagonalSeparated, ``self_overlap, ``Matching, ``matching_iff, ``BinarySheaf, ``Pair,
    ``toPair, ``toPair_bijective, ``sectionEquiv, ``sectionCone, ``sectionConeIsLimit]

-- The original cross-overlap agreement implies agreement on the whole
-- self-overlap of the second leg, with no monicity hypothesis on that leg.
example {C : Type u} [Category.{v} C] [HasPullbacks C] {U V X : C}
    (j : U ⟶ X) (p : V ⟶ X) (F : Cᵒᵖ ⥤ Type w)
    (sep : DiagonalSeparated j p F) {a : F.obj (op U)} {b : F.obj (op V)}
    (h : restrict F (pullback.fst j p) a = restrict F (pullback.snd j p) b) :
    restrict F (r₁ p) b = restrict F (r₂ p) b :=
  self_overlap j p F sep h

-- The public root exposes the actual limit of the original restriction cone.
noncomputable example {C : Type u} [Category.{v} C] [HasPullbacks C] {U V X : C}
    (j : U ⟶ X) [Mono j] (p : V ⟶ X) (F : Cᵒᵖ ⥤ Type w)
    (sep : DiagonalSeparated j p F) (cover : BinarySheaf j p F) :
    IsLimit (sectionCone j p F) :=
  sectionConeIsLimit j p F sep cover

example : List Lean.Name :=
  [``binaryArrows, ``binaryPresieve, ``compatible_iff_matching,
    ``binarySheaf_iff_isSheafFor, ``diagonalSeparated_of_isSeparatedFor,
    ``sectionConeIsLimit_of_sheaf, ``coverSquare, ``coverSquare_isPullback,
    ``isPullback_coverSquare_op_map, ``mayerVietorisSquare, ``mayerVietorisSquare_toSquare,
    ``isPullback_square_op_map_of_sheaf, ``mayerVietorisSquare_of_isPullback,
    ``mayerVietorisSquare_of_isPullback_toSquare]

-- The actual stock Mayer-Vietoris square keeps all four original morphisms.
-- Its only monicity hypothesis is on the first covering leg.
noncomputable example {C : Type u} [Category.{v} C] [HasPullbacks C]
    {U V X : C} (j : U ⟶ X) [Mono j] (p : V ⟶ X)
    (J : GrothendieckTopology C) [HasWeakSheafify J (Type v)]
    (hCover : Sieve.ofTwoArrows j p ∈ J X)
    (hSeparate : Sieve.ofTwoArrows (δ p) (sR j p) ∈ J (R p)) :
    let Q := mayerVietorisSquare j p J hCover hSeparate
    Q.toSquare.f₁₂ = pullback.fst j p ∧
      Q.toSquare.f₁₃ = pullback.snd j p ∧
      Q.toSquare.f₂₄ = j ∧ Q.toSquare.f₃₄ = p :=
  ⟨rfl, rfl, rfl, rfl⟩

-- A supplied pullback square is retained literally by the stock constructor.
noncomputable example {C : Type u} [Category.{v} C] [HasPullbacks C]
    (sq : Square C) [Mono sq.f₂₄] (hsq : sq.IsPullback)
    (J : GrothendieckTopology C) [HasWeakSheafify J (Type v)]
    (hCover : Sieve.ofTwoArrows sq.f₂₄ sq.f₃₄ ∈ J sq.X₄)
    (hSeparate : Sieve.ofTwoArrows (δ sq.f₃₄) (sR sq.f₂₄ sq.f₃₄) ∈ J (R sq.f₃₄)) :
    (mayerVietorisSquare_of_isPullback J sq hsq hCover hSeparate).toSquare = sq :=
  mayerVietorisSquare_of_isPullback_toSquare J sq hsq hCover hSeparate
