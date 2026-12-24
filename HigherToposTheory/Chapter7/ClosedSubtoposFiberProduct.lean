module

public import HigherToposTheory.Chapter7.ClosedSubtoposPullback
public import HigherToposTheory.Chapter7.ProperGeometricMorphisms

import HigherToposTheory.Chapter6.SelfProductSquares
import HigherToposTheory.Chapter7.LeftAdjointableFullSubcategories
import HigherToposTheory.Chapter7.MonomorphismPullbackSquares
import HigherToposTheory.Chapter7.RTopMonomorphisms

/-!
# HTT Proposition 7.3.2.12: closed subtopoi and fiber products in `RTop`

Let `π_* : X ⟶ Y` be a geometric morphism of ∞-topoi with left adjoint `π^*`, and `U ∈ Sub(1_Y)`. We
prove the last clause of HTT Proposition 7.3.2.12: the square
```
X/π^*U ---> Y/U
  |          |
  v          v
  X -------> Y
```
is a pullback square of the ∞-category `RTop` of ∞-topoi and geometric morphisms. The other clauses
are in `HigherToposTheory.Chapter7.ClosedSubtoposPullback`; left adjointability is repeated here for
the square of `RTop`.

The inclusions `X/π^*U ⟶ X` and `Y/U ⟶ Y` are monomorphisms of `RTop`. By the criterion for
pullback squares with two parallel monomorphisms it is enough to show that a geometric morphism
`φ_* : Z ⟶ X` factors through `X/π^*U` if `π_* φ_*` factors through `Y/U` up to equivalence. This
is `range_le_closedSubtopos_iff_comp`.

The printed proposition has `U ∈ Sub(1_X)`, a misprint for `U ∈ Sub(1_Y)`: the closed subtopos
`Y/U` and the object `π^*U` need an object `U` of `Y`. For the pullback property `U` can be any
object of `Y`.

## Main results

- `isPullbackSquare_of_closedSubtopos_sides`: every square of `RTop` whose vertical sides are the
  two inclusions and whose lower side is `π_*` is a pullback square.
- `isLeftAdjointableToposSquare_of_closedSubtopos_sides`: such a square is left adjointable if its
  upper side is the restriction of `π_*`.
- `exists_isPullbackSquare_closedSubtopos`: the proposition, with the existence of the square.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.ProperGeometricMorphisms HigherToposTheory.ClosedSubtoposPullback
open HigherToposTheory.ClosedComplementSubtopos HigherToposTheory.ClosedSubtoposLocalization
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open scoped Simplicial

universe u

namespace HigherToposTheory.ClosedSubtoposFiberProduct

noncomputable section

/-! ### Edges of `RTop` and geometric morphisms -/

private theorem yonedaEquiv_ι (e : (Δ[1] : SSet.{u + 2}) ⟶ rTop.{u}) :
    (SSet.yonedaEquiv e).1 = SSet.yonedaEquiv (e ≫ rTop.ι) := by
  rw [SSet.yonedaEquiv_comp]
  rfl

/-- A geometric morphism `p_* : X ⟶ Y` as an edge of `RTop` from `X` to `Y`. -/
private def side {X Y : SSet.{u + 1}} (p : GeometricMorphism.{u, u + 1} X Y) :
    Edge (toposVertex p.sourceTopos) (toposVertex p.targetTopos) :=
  Edge.mk (SSet.yonedaEquiv (geometricMorphismEdge p))
    (by
      apply Subtype.ext
      apply catInfinity.vertexEquiv.{u + 1}.injective
      obtain ⟨h, -, -⟩ := edgeFunctor_geometricMorphismEdge p
      change catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 1 (SSet.yonedaEquiv
        (geometricMorphismEdge p)).1) = _
      rw [yonedaEquiv_ι, h]
      exact (Equiv.apply_symm_apply _ _).symm)
    (by
      apply Subtype.ext
      apply catInfinity.vertexEquiv.{u + 1}.injective
      obtain ⟨-, h, -⟩ := edgeFunctor_geometricMorphismEdge p
      change catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 0 (SSet.yonedaEquiv
        (geometricMorphismEdge p)).1) = _
      rw [yonedaEquiv_ι, h]
      exact (Equiv.apply_symm_apply _ _).symm)

private theorem side_edge {X Y : SSet.{u + 1}} (p : GeometricMorphism.{u, u + 1} X Y) :
    SSet.yonedaEquiv.symm (side p).edge = geometricMorphismEdge p :=
  Equiv.symm_apply_apply _ _

private theorem exists_geometricMorphism_of_simplex (e : (rTop.{u} : SSet.{u + 2}) _⦋1⦌)
    {A B : SmallQuasicategory.{u + 1}}
    (hA : catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 1 e.1) = A)
    (hB : catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 0 e.1) = B) :
    ∃ p : GeometricMorphism.{u, u + 1} A.1 B.1,
      ((catInfinity.edgeEquiv.{u + 1} A B).symm p.pushforward).val = SSet.yonedaEquiv.symm e.1 := by
  subst hA hB
  obtain ⟨p, hp⟩ := isGeometricMorphismEdge_of_mem_rTop e
  refine ⟨p, ?_⟩
  rw [hp]
  exact congrArg Subtype.val ((catInfinity.edgeEquiv.{u + 1} _ _).symm_apply_apply
    (coherentEdgeOfSimplex e.1))

/-- Every edge of `RTop` between two ∞-topoi is given by a geometric morphism. -/
private theorem exists_eq_side {X Y : SSet.{u + 1}} {hX : IsInfinityTopos.{u, u + 1} X}
    {hY : IsInfinityTopos.{u, u + 1} Y} (e : Edge (toposVertex hX) (toposVertex hY)) :
    ∃ p : GeometricMorphism.{u, u + 1} X Y, e = side p := by
  obtain ⟨p, hp⟩ := exists_geometricMorphism_of_simplex e.edge (A := toSmallQuasicategory hX)
    (B := toSmallQuasicategory hY)
    ((congrArg (fun v ↦ catInfinity.vertexEquiv.{u + 1} v.1) e.src_eq).trans
      (Equiv.apply_symm_apply _ _))
    ((congrArg (fun v ↦ catInfinity.vertexEquiv.{u + 1} v.1) e.tgt_eq).trans
      (Equiv.apply_symm_apply _ _))
  refine ⟨p, Edge.ext (Subtype.ext ?_)⟩
  change e.edge.1 = (SSet.yonedaEquiv (geometricMorphismEdge p)).1
  rw [yonedaEquiv_ι, geometricMorphismEdge_ι]
  exact ((SSet.yonedaEquiv.symm_apply_eq).1 hp.symm)

/-- Every vertex of `RTop` is an ∞-topos. -/
private theorem exists_eq_toposVertex (z : (rTop.{u} : SSet.{u + 2}) _⦋0⦌) :
    ∃ (Z : SSet.{u + 1}) (hZ : IsInfinityTopos.{u, u + 1} Z), z = toposVertex hZ :=
  ⟨_, isInfinityTopos_of_mem_rTop z, Subtype.ext
    ((catInfinity.vertexEquiv.{u + 1}).symm_apply_apply z.1).symm⟩

/-! ### The comparison isomorphism of a square with given sides -/

private theorem exists_iso_transport {A B C D A' B' C' D' : SmallQuasicategory.{u}}
    (hA : A = A') (hB : B = B') (hC : C = C') (hD : D = D')
    {t : A.1 ⟶ B.1} {r : B.1 ⟶ D.1} {l : A.1 ⟶ C.1} {b : C.1 ⟶ D.1}
    {t' : A'.1 ⟶ B'.1} {r' : B'.1 ⟶ D'.1} {l' : A'.1 ⟶ C'.1} {b' : C'.1 ⟶ D'.1}
    (ht : t = eqToHom (congrArg Subtype.val hA) ≫ t' ≫ eqToHom (congrArg Subtype.val hB).symm)
    (hr : r = eqToHom (congrArg Subtype.val hB) ≫ r' ≫ eqToHom (congrArg Subtype.val hD).symm)
    (hl : l = eqToHom (congrArg Subtype.val hA) ≫ l' ≫ eqToHom (congrArg Subtype.val hC).symm)
    (hb : b = eqToHom (congrArg Subtype.val hC) ≫ b' ≫ eqToHom (congrArg Subtype.val hD).symm)
    (θ : mapHomotopyCategory t ⋙ mapHomotopyCategory r ≅
      mapHomotopyCategory l ⋙ mapHomotopyCategory b) :
    ∃ θ' : mapHomotopyCategory t' ⋙ mapHomotopyCategory r' ≅
      mapHomotopyCategory l' ⋙ mapHomotopyCategory b',
      IsLeftAdjointableSquare θ ↔ IsLeftAdjointableSquare θ' := by
  subst hA hB hC hD
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at ht hr hl hb
  subst ht hr hl hb
  exact ⟨θ, Iff.rfl⟩

private theorem eq_of_edge_eq {X Y : SSet.{u + 1}} (p : GeometricMorphism.{u, u + 1} X Y)
    {e : (Δ[1] : SSet.{u + 2}) ⟶ rTop.{u}} (he : e = geometricMorphismEdge p)
    {A B : SmallQuasicategory.{u + 1}}
    (hs : catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 1
      (SSet.yonedaEquiv (e ≫ rTop.ι))) = A)
    (ht : catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 0
      (SSet.yonedaEquiv (e ≫ rTop.ι))) = B) :
    ∃ (hA : A = toSmallQuasicategory p.sourceTopos) (hB : B = toSmallQuasicategory p.targetTopos),
      eqToHom (congrArg Subtype.val hs).symm ≫ edgeFunctor (SSet.yonedaEquiv (e ≫ rTop.ι)) ≫
          eqToHom (congrArg Subtype.val ht) =
        eqToHom (congrArg Subtype.val hA) ≫ p.pushforward ≫
          eqToHom (congrArg Subtype.val hB).symm := by
  subst he hs ht
  obtain ⟨h₁, h₀, h⟩ := edgeFunctor_geometricMorphismEdge p
  exact ⟨h₁, h₀, by simpa using h⟩

/-- The comparison isomorphism of a square of `RTop` whose sides are given geometric morphisms. The
square is left adjointable if and only if this isomorphism is. -/
theorem exists_iso_of_sides {X' X Y' Y : SSet.{u + 1}}
    (q' : GeometricMorphism.{u, u + 1} X' X) (p' : GeometricMorphism.{u, u + 1} X' Y')
    (p : GeometricMorphism.{u, u + 1} X Y) (q : GeometricMorphism.{u, u + 1} Y' Y)
    {σ : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u}}
    (hTop : squareTopEdge σ = geometricMorphismEdge q')
    (hBot : squareBottomEdge σ = geometricMorphismEdge q)
    (hLeft : squareLeftEdge σ = geometricMorphismEdge p')
    (hRight : squareRightEdge σ = geometricMorphismEdge p) :
    ∃ θ : mapHomotopyCategory q'.pushforward ⋙ mapHomotopyCategory p.pushforward ≅
      mapHomotopyCategory p'.pushforward ⋙ mapHomotopyCategory q.pushforward,
      IsLeftAdjointableToposSquare σ ↔ IsLeftAdjointableSquare θ := by
  obtain ⟨hA, hB, ht⟩ := eq_of_edge_eq q' hTop (squareTopEdge_src σ) (squareTopEdge_tgt σ)
  obtain ⟨_, hD, hr⟩ := eq_of_edge_eq p hRight (squareRightEdge_src σ) (squareRightEdge_tgt σ)
  obtain ⟨_, hC, hl⟩ := eq_of_edge_eq p' hLeft (squareLeftEdge_src σ) (squareLeftEdge_tgt σ)
  obtain ⟨_, _, hb⟩ := eq_of_edge_eq q hBot (squareBottomEdge_src σ) (squareBottomEdge_tgt σ)
  exact exists_iso_transport (A' := toSmallQuasicategory q'.sourceTopos)
    (B' := toSmallQuasicategory q'.targetTopos) (C' := toSmallQuasicategory p'.targetTopos)
    (D' := toSmallQuasicategory p.targetTopos) hA hB hC hD ht hr hl hb (toposSquareIso σ)

private theorem isSquareWithSides_iff {X' X Y' Y : SSet.{u + 1}}
    (q' : GeometricMorphism.{u, u + 1} X' X) (p' : GeometricMorphism.{u, u + 1} X' Y')
    (p : GeometricMorphism.{u, u + 1} X Y) (q : GeometricMorphism.{u, u + 1} Y' Y)
    {σ : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u}} :
    IsSquareWithSides σ (side q') (side p') (side p) (side q) ↔
      squareTopEdge σ = geometricMorphismEdge q' ∧ squareBottomEdge σ = geometricMorphismEdge q ∧
      squareLeftEdge σ = geometricMorphismEdge p' ∧
      squareRightEdge σ = geometricMorphismEdge p := by
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    rw [side_edge] at h₁ h₂ h₃ h₄
    exact ⟨h₁.symm, h₄.symm, h₂.symm, h₃.symm⟩
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    exact ⟨(side_edge _).trans h₁.symm, (side_edge _).trans h₃.symm, (side_edge _).trans h₄.symm,
      (side_edge _).trans h₂.symm⟩

private theorem homMk_side_comp_eq {X' X Y' Y : SSet.{u + 1}}
    (q' : GeometricMorphism.{u, u + 1} X' X) (p' : GeometricMorphism.{u, u + 1} X' Y')
    (p : GeometricMorphism.{u, u + 1} X Y) (q : GeometricMorphism.{u, u + 1} Y' Y)
    (H : AreHomotopic (q'.pushforward ≫ p.pushforward) (p'.pushforward ≫ q.pushforward)) :
    homMk (side q') ≫ homMk (side p) = homMk (side p') ≫ homMk (side q) := by
  obtain ⟨σ, h⟩ := exists_toposSquare_of_areHomotopic q' p' p q H
  exact ((isSquareWithSides_iff q' p' p q).2 h).homMk_comp_eq

private theorem exists_iso_of_homMk_comp_eq {X' X Y' Y : SSet.{u + 1}}
    (q' : GeometricMorphism.{u, u + 1} X' X) (p' : GeometricMorphism.{u, u + 1} X' Y')
    (p : GeometricMorphism.{u, u + 1} X Y) (q : GeometricMorphism.{u, u + 1} Y' Y)
    (H : homMk (side q') ≫ homMk (side p) = homMk (side p') ≫ homMk (side q)) :
    Nonempty (mapHomotopyCategory q'.pushforward ⋙ mapHomotopyCategory p.pushforward ≅
      mapHomotopyCategory p'.pushforward ⋙ mapHomotopyCategory q.pushforward) := by
  obtain ⟨σ, h⟩ := SliceClassification.exists_square_of_comp_eq _ _ _ _ H
  obtain ⟨h₁, h₂, h₃, h₄⟩ := (isSquareWithSides_iff q' p' p q).1 h
  obtain ⟨θ, -⟩ := exists_iso_of_sides q' p' p q h₁ h₂ h₃ h₄
  exact ⟨θ⟩

private theorem isIso_homMk_mk'_iff {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌}
    (e : Edge x y) : IsIso (homMk (Edge.mk' e.edge)) ↔ IsIso (homMk e) := by
  obtain ⟨e, rfl, rfl⟩ := e
  exact Iff.rfl

private theorem categoricalEquivalences_eqToHom {A B : SSet.{u}} (h : A = B) :
    categoricalEquivalences (eqToHom h) :=
  categoricalEquivalences.of_isIso _

private theorem isIso_homMk_side_identity {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) :
    IsIso (homMk (side (identityGeometricMorphism hX))) := by
  rw [← isIso_homMk_mk'_iff, isIso_homMk_rTop_iff]
  change categoricalEquivalences (edgeFunctor
    (SSet.yonedaEquiv (geometricMorphismEdge (identityGeometricMorphism hX))).1)
  rw [yonedaEquiv_ι]
  obtain ⟨_, _, h⟩ := edgeFunctor_geometricMorphismEdge (identityGeometricMorphism hX)
  rw [h]
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences_eqToHom _)
    (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.id_mem X)
      (categoricalEquivalences_eqToHom _))

/-- A strict factorization of a geometric morphism gives a factorization in `RTop`. -/
private theorem exists_edge_of_comp_eq {Z W X : SSet.{u + 1}} (k : GeometricMorphism.{u, u + 1} Z W)
    (i : GeometricMorphism.{u, u + 1} W X) (f : GeometricMorphism.{u, u + 1} Z X)
    (h : k.pushforward ≫ i.pushforward = f.pushforward) :
    ∃ k' : Edge (toposVertex f.sourceTopos) (toposVertex i.sourceTopos),
      homMk k' ≫ homMk (side i) = homMk (side f) := by
  let idZ := identityGeometricMorphism f.sourceTopos
  let idX := identityGeometricMorphism f.targetTopos
  have h₁ : homMk (side k) ≫ homMk (side i) = homMk (side f) ≫ homMk (side idX) :=
    homMk_side_comp_eq k f i idX (by
      rw [h, identityGeometricMorphism_pushforward, Category.comp_id]
      exact AreHomotopic.refl _)
  have h₂ : homMk (side f) ≫ homMk (side idX) = homMk (side idZ) ≫ homMk (side f) :=
    homMk_side_comp_eq f idZ idX f (by
      rw [identityGeometricMorphism_pushforward, identityGeometricMorphism_pushforward,
        Category.comp_id, Category.id_comp]
      exact AreHomotopic.refl _)
  have := isIso_homMk_side_identity f.sourceTopos
  obtain ⟨k', hk'⟩ : ∃ k' : Edge (toposVertex f.sourceTopos) (toposVertex i.sourceTopos),
      homMk k' = inv (homMk (side idZ)) ≫ homMk (side k) :=
    exists_edge_of_homotopyCategory_hom (x := HomotopyCategory.mk (toposVertex f.sourceTopos))
      (y := HomotopyCategory.mk (toposVertex i.sourceTopos))
      (inv (homMk (side idZ)) ≫ homMk (side k))
  refine ⟨k', ?_⟩
  rw [hk', Category.assoc, IsIso.inv_comp_eq, h₁, h₂]

/-! ### The proposition -/

section Main

variable {X Y : SSet.{u + 1}} [X.Quasicategory] [Y.Quasicategory]

/-- The inclusion `X/V ⟶ X` of a closed subtopos is a monomorphism of `RTop`. -/
private theorem isMonomorphism_side_closedSubtopos (V : X _⦋0⦌)
    (i : GeometricMorphism.{u, u + 1} (closedSubtopos X V : SSet.{u + 1}) X)
    (hi : i.pushforward = (closedSubtopos X V).ι) : IsMonomorphism (side i) := by
  have : Mono i.pushforward := by
    rw [hi]
    infer_instance
  refine isMonomorphism_of_geometricMorphismEdge i ?_ (side i) (side_edge i)
  have := isClosedUnderIsomorphisms_isTrivialOn (C := X) V
  rw [hi]
  exact quasicategoryIsofibrations_fullSubcategory_ι _

/-- **HTT Proposition 7.3.2.12, fiber products in `RTop`.** Let `π_* : X ⟶ Y` be a geometric
morphism of ∞-topoi and `U` an object of `Y`. Every square of the ∞-category `RTop` of the form
```
X/π^*U ---> Y/U
  |          |
  v          v
  X -------> Y
```
whose vertical sides are the inclusions of the closed subtopoi and whose lower side is `π_*`, is a
pullback square. -/
theorem isPullbackSquare_of_closedSubtopos_sides (π : GeometricMorphism.{u, u + 1} X Y) (U : Y _⦋0⦌)
    {i : GeometricMorphism.{u, u + 1}
      (closedSubtopos X (π.inverseImage.app (op ⦋0⦌) U) : SSet.{u + 1}) X}
    {j : GeometricMorphism.{u, u + 1} (closedSubtopos Y U : SSet.{u + 1}) Y}
    {r : GeometricMorphism.{u, u + 1}
      (closedSubtopos X (π.inverseImage.app (op ⦋0⦌) U) : SSet.{u + 1})
      (closedSubtopos Y U : SSet.{u + 1})}
    (hi : i.pushforward = (closedSubtopos X (π.inverseImage.app (op ⦋0⦌) U)).ι)
    (hj : j.pushforward = (closedSubtopos Y U).ι)
    {σ : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u}}
    (hTop : squareTopEdge σ = geometricMorphismEdge r)
    (hBot : squareBottomEdge σ = geometricMorphismEdge π)
    (hLeft : squareLeftEdge σ = geometricMorphismEdge i)
    (hRight : squareRightEdge σ = geometricMorphismEdge j) : IsPullbackSquare σ := by
  refine (((isSquareWithSides_iff r i j π).2
    ⟨hTop, hBot, hLeft, hRight⟩).isPullbackSquare_iff_of_isMonomorphism
      (isMonomorphism_side_closedSubtopos _ i hi) (isMonomorphism_side_closedSubtopos _ j hj)).2 ?_
  intro z za zb h
  obtain ⟨Z, hZ, rfl⟩ := exists_eq_toposVertex z
  let : Z.Quasicategory := hZ.quasicategory
  obtain ⟨a, rfl⟩ := exists_eq_side za
  obtain ⟨b, rfl⟩ := exists_eq_side zb
  obtain ⟨θ⟩ := exists_iso_of_homMk_comp_eq a b j π h
  have hb : IsGeometricMorphism b.pushforward := ⟨_, b.adjunction, b.leftExact⟩
  have := isClosedUnderIsomorphisms_isTrivialOn (C := Y) U
  -- `π b` factors through `Y/U` up to equivalence, hence strictly
  have hr : Subcomplex.range (b.pushforward ≫ π.pushforward) ≤ closedSubtopos Y U := by
    refine range_le_fullSubcategory_of_vertices _ _ fun z ↦ ?_
    refine (isTrivialOn Y U).prop_of_iso (θ.app (HomotopyCategory.mk z)) ?_
    change isTrivialOn Y U (HomotopyCategory.mk (j.pushforward.app (op ⦋0⦌)
      (a.pushforward.app (op ⦋0⦌) z)))
    rw [hj]
    exact (mem_fullSubcategory_obj_zero _ _).1 (a.pushforward.app (op ⦋0⦌) z).2
  replace hr := (range_le_closedSubtopos_iff_comp hZ hb π.adjunction U).2 hr
  have hk : IsGeometricMorphism (Subcomplex.lift b.pushforward hr) := by
    rw [isGeometricMorphism_comp_closedSubtopos_ι_iff _
      (exists_isInfinityLimit_of_isInfinityTopos b.targetTopos)
      (isGeometricMorphism_closedSubtopos_ι b.targetTopos _), Subcomplex.lift_ι]
    exact hb
  obtain ⟨kL, hkL, hlex⟩ := hk
  exact exists_edge_of_comp_eq ⟨hZ, i.sourceTopos, _, kL, hkL, hlex⟩ i b
    (hi ▸ Subcomplex.lift_ι b.pushforward hr)

/-- **HTT Proposition 7.3.2.12, left adjointability in `RTop`.** Every square of `RTop` whose
sides are the restriction `X/π^*U ⟶ Y/U` of `π_*`, the two inclusions and `π_*` itself is left
adjointable. -/
theorem isLeftAdjointableToposSquare_of_closedSubtopos_sides (π : GeometricMorphism.{u, u + 1} X Y)
    (U : Y _⦋0⦌)
    {i : GeometricMorphism.{u, u + 1}
      (closedSubtopos X (π.inverseImage.app (op ⦋0⦌) U) : SSet.{u + 1}) X}
    {j : GeometricMorphism.{u, u + 1} (closedSubtopos Y U : SSet.{u + 1}) Y}
    {r : GeometricMorphism.{u, u + 1}
      (closedSubtopos X (π.inverseImage.app (op ⦋0⦌) U) : SSet.{u + 1})
      (closedSubtopos Y U : SSet.{u + 1})}
    (hi : i.pushforward = (closedSubtopos X (π.inverseImage.app (op ⦋0⦌) U)).ι)
    (hj : j.pushforward = (closedSubtopos Y U).ι)
    (hr : r.pushforward = closedSubtoposDirectImage π.adjunction U)
    {σ : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u}}
    (hTop : squareTopEdge σ = geometricMorphismEdge r)
    (hBot : squareBottomEdge σ = geometricMorphismEdge π)
    (hLeft : squareLeftEdge σ = geometricMorphismEdge i)
    (hRight : squareRightEdge σ = geometricMorphismEdge j) : IsLeftAdjointableToposSquare σ := by
  obtain ⟨θ, hθ⟩ := exists_iso_of_sides r i j π hTop hBot hLeft hRight
  rw [hθ]
  have : (closedSubtopos X (π.inverseImage.app (op ⦋0⦌) U) : SSet.{u + 1}).Quasicategory :=
    i.sourceTopos.quasicategory
  have : (closedSubtopos Y U : SSet.{u + 1}).Quasicategory := j.sourceTopos.quasicategory
  refine isLeftAdjointableSquare_of_fullyFaithful_vertical
    (q'L := closedSubtoposInverseImage π.leftExact U)
    (hj ▸ closedSubtopos_inclusion_isFullyFaithful _)
    (hi ▸ closedSubtopos_inclusion_isFullyFaithful _) π.adjunction
    (hr ▸ isQuasicategoryLeftAdjoint_closedSubtoposInverseImage π.adjunction π.leftExact U) ?_ θ
  rw [hi, hj, closedSubtoposInverseImage_ι]
  exact AreHomotopic.refl _

/-- **HTT Proposition 7.3.2.12, the fiber product in `RTop`.** Let `π_* : X ⟶ Y` be a geometric
morphism of ∞-topoi and `U` an element of `Sub(1_Y)`. There is a square of the ∞-category `RTop`
```
X/π^*U ---> Y/U
  |          |
  v          v
  X -------> Y
```
whose vertical sides are the inclusions of the closed subtopoi, whose lower side is `π_*` and whose
upper side is the restriction of `π_*`. It is left adjointable and a pullback square: it exhibits
`X/π^*U` as the fiber product of `X` and `Y/U` over `Y`. The printed text has `U ∈ Sub(1_X)`, a
misprint for `U ∈ Sub(1_Y)`. -/
theorem exists_isPullbackSquare_closedSubtopos (π : GeometricMorphism.{u, u + 1} X Y)
    (U : SubterminalClass Y) :
    let V : SubterminalClass X :=
      subterminalClassMap π.leftExact (exists_isInfinityLimit_of_isInfinityTopos π.targetTopos) U
    ∃ (i : GeometricMorphism.{u, u + 1} (closedSubtoposOfSubterminal X V : SSet.{u + 1}) X)
      (j : GeometricMorphism.{u, u + 1} (closedSubtoposOfSubterminal Y U : SSet.{u + 1}) Y)
      (r : GeometricMorphism.{u, u + 1} (closedSubtoposOfSubterminal X V : SSet.{u + 1})
        (closedSubtoposOfSubterminal Y U : SSet.{u + 1}))
      (σ : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u}),
      i.pushforward = (closedSubtoposOfSubterminal X V).ι ∧
      j.pushforward = (closedSubtoposOfSubterminal Y U).ι ∧
      r.pushforward ≫ j.pushforward = i.pushforward ≫ π.pushforward ∧
      squareTopEdge σ = geometricMorphismEdge r ∧ squareBottomEdge σ = geometricMorphismEdge π ∧
      squareLeftEdge σ = geometricMorphismEdge i ∧ squareRightEdge σ = geometricMorphismEdge j ∧
      IsLeftAdjointableToposSquare σ ∧ IsPullbackSquare σ := by
  induction U using Quotient.inductionOn with
  | h U =>
    have hX := π.sourceTopos
    have hY := π.targetTopos
    let V := π.inverseImage.app (op ⦋0⦌) U.1
    obtain ⟨iL, hiL, hiL'⟩ := isGeometricMorphism_closedSubtopos_ι hX V
    obtain ⟨jL, hjL, hjL'⟩ := isGeometricMorphism_closedSubtopos_ι hY U.1
    obtain ⟨rL, hrL, hrL'⟩ := isGeometricMorphism_closedSubtoposDirectImage
      (exists_isInfinityLimit_of_isInfinityTopos hY) π.adjunction π.leftExact U.1
    let i : GeometricMorphism.{u, u + 1} (closedSubtopos X V : SSet.{u + 1}) X :=
      ⟨isInfinityTopos_closedSubtopos hX V, hX, _, iL, hiL, hiL'⟩
    let j : GeometricMorphism.{u, u + 1} (closedSubtopos Y U.1 : SSet.{u + 1}) Y :=
      ⟨isInfinityTopos_closedSubtopos hY U.1, hY, _, jL, hjL, hjL'⟩
    let r : GeometricMorphism.{u, u + 1} (closedSubtopos X V : SSet.{u + 1})
        (closedSubtopos Y U.1 : SSet.{u + 1}) :=
      ⟨i.sourceTopos, j.sourceTopos, _, rL, hrL, hrL'⟩
    have w : r.pushforward ≫ j.pushforward = i.pushforward ≫ π.pushforward :=
      closedSubtoposDirectImage_ι π.adjunction U.1
    obtain ⟨σ, h₁, h₂, h₃, h₄⟩ := exists_toposSquare_of_areHomotopic r i j π
      (w ▸ AreHomotopic.refl _)
    exact ⟨i, j, r, σ, rfl, rfl, w, h₁, h₂, h₃, h₄,
      isLeftAdjointableToposSquare_of_closedSubtopos_sides π U.1 rfl rfl rfl h₁ h₂ h₃ h₄,
      isPullbackSquare_of_closedSubtopos_sides π U.1 rfl rfl h₁ h₂ h₃ h₄⟩

end Main

end

end HigherToposTheory.ClosedSubtoposFiberProduct
