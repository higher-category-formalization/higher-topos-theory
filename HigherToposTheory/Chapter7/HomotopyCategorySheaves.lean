module

public import HigherToposTheory.Chapter4.PushoutPasting
public import HigherToposTheory.Chapter6.CoveringSievePlusConstruction
public import HigherToposTheory.Chapter6.GeometricMorphismComposition
public import HigherToposTheory.Chapter7.ClosedComplementSubtopos
public import HigherToposTheory.Chapter7.PullbackSquareFibres
public import HigherToposTheory.Chapter7.SieveSubobjects
import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter2.NCategoryTruncation
import HigherToposTheory.Chapter5.ArrowsInvertedByObjects
import HigherToposTheory.Chapter5.IndNCategories
import HigherToposTheory.Chapter5.PresheafRestrictionAdjoint
import HigherToposTheory.Chapter6.ConnectiveMorphisms
import HigherToposTheory.Chapter6.DiagonalConnectivity
import HigherToposTheory.Chapter6.EffectiveEpimorphismBaseChange
import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import HigherToposTheory.Chapter6.SelfProductSquares
import HigherToposTheory.Chapter6.SliceGeometricMorphism
import HigherToposTheory.Chapter7.EffectiveEpimorphismZeroTruncation
import HigherToposTheory.Chapter7.InfinityToposConnectivity
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter7.LeftAdjointableReflections
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import all HigherToposTheory.Chapter5.DiagramsIntoTruncated
import all HigherToposTheory.Chapter5.LocalizationLeftAdjoints
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
import all HigherToposTheory.Chapter6.CoveringSievePlusConstruction
import all HigherToposTheory.Chapter6.GrothendieckTopologies
import all HigherToposTheory.Chapter6.SlicePullbackSquares

/-!
# Sheaves on an ∞-category and on its homotopy category

[HTT Remark 7.2.1.16](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=741) (April 2017, printed
p. 723). Let `J` be a Grothendieck topology on a small ∞-category `C`. It is the same as a topology
on the homotopy category `hC`, so it gives a topology `nerveTopology J` on the nerve `N(hC)`. The
remark says that the square of ∞-topoi
```
  Shv(C)    ⟶   P(C)
    |             |
    v             v
Shv(N(hC)) ⟶ P(N(hC))
```
is cartesian. Here the vertical map on the right is the geometric morphism whose inverse image is
the restriction of presheaves along `θ : C ⟶ N(hC)`. Its direct image `R` is right Kan extension.

The ∞-category of ∞-topoi and its pullbacks are not available, so we prove the universal property: a
geometric morphism `p : Y ⟶ P(C)` takes values in `Shv(C)` if and only if `p ≫ R` takes values in
`Shv(N(hC))` (`range_le_sheavesOnSite_iff_comp`). The statement for the ∞-categories `Fun_*(Y, -)`
is in `Chapter7/HomotopyCategorySheavesPullback.lean`.

## Proof

1. `p` takes values in `Shv(C)` exactly when its inverse image `L` inverts the monomorphisms
   `m : U ⟶ j(c)` corresponding to covering sieves (`range_le_sheavesOnSite_iff`).
2. Let `m' : U' ⟶ j(θ(c))` correspond to the same sieve as `m`. Then `m` is the base change of
   `θ^* m'` along the canonical morphism `q : j(c) ⟶ θ^* j(θ(c))`
   (`exists_isPullbackSquare_restrict`). At an object `d` the morphism `q` is the map from
   `Map(d, c)` to its set of components, so it is an effective epimorphism.
3. `L` preserves the cartesian square and the effective epimorphism. Equivalences are stable under
   base change and descend along effective epimorphisms, so `L` inverts `m` if and only if it
   inverts `θ^* m'` (`isIso_map_iff_isIso_map_restrict`).

The morphisms `θ^* m'` are morphisms between discrete presheaves
(`isTruncatedObject_of_mem_discreteCoveringMaps`), and a left exact left adjoint to an ∞-topos
inverts them if and only if it inverts the covering monomorphisms
(`forall_isIso_map_coveringSubobjectMaps_iff`). So as a left exact localization, `P(C) ⟶ Shv(C)` is
given by inverting morphisms between discrete objects. This is the first sentence of the remark for a
topology on `C`. "Left exact" cannot be omitted: see the note of row 7.2.1.16 in `docs/ledger.csv`.

The last sentence of the remark, that `Shv(N(hC))` and `P(N(hC))` are 1-localic, is false for general
`C`; the same note gives a reference.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.ClosedComplementSubtopos
open HigherToposTheory.CoveringSievePlus (restrict)
open HigherToposTheory.SieveSubobjects
open scoped Simplicial CategoryTheory.Prod

universe u v w

namespace HigherToposTheory.HomotopyCategorySheaves

noncomputable section

/-! ### The nerve of the homotopy category -/

section Nerve

variable (C : SSet.{u})

/-- The canonical map `C ⟶ N(hC)`. -/
abbrev toNerve : C ⟶ nerve C.HomotopyCategory := nerveAdjunction.unit.app C

/-- The equivalence from `h(N(hC))` to `hC`. -/
private abbrev nerveEquivalence :
    (nerve C.HomotopyCategory).HomotopyCategory ≌ C.HomotopyCategory :=
  Cat.equivOfIso (asIso (nerveAdjunction.counit.app (Cat.of C.HomotopyCategory)))

private theorem toNerve_comp_counit :
    mapHomotopyCategory (toNerve C) ⋙ (nerveEquivalence C).functor = 𝟭 _ :=
  congrArg Cat.Hom.toFunctor (nerveAdjunction.left_triangle_components C)

private theorem full_faithful_toNerve : (mapHomotopyCategory (toNerve C)).Full ∧
    (mapHomotopyCategory (toNerve C)).Faithful := by
  have e := eqToIso (toNerve_comp_counit C)
  exact ⟨Functor.Full.of_comp_faithful_iso e, Functor.Faithful.of_comp_iso e⟩

theorem toNerve_vertex_surjective :
    Function.Surjective ((toNerve C).app (op ⦋0⦌) : C _⦋0⦌ → _) := by
  intro a
  obtain ⟨X, rfl⟩ := ComposableArrows.mk₀_surjective a
  obtain ⟨c, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective X
  exact ⟨c, nerveEquiv.injective (nerveAdjunction_unit_vertex c)⟩

variable {C}

/-- Every morphism between vertices of `C` in `N(hC)` is the class of an edge of `C`. -/
theorem exists_homMk_map_toNerve [C.Quasicategory] {d c : C _⦋0⦌}
    (g : HomotopyCategory.mk ((toNerve C).app (op ⦋0⦌) d) ⟶
      HomotopyCategory.mk ((toNerve C).app (op ⦋0⦌) c)) :
    ∃ e : Edge d c, homMk (e.map (toNerve C)) = g := by
  have := (full_faithful_toNerve C).1
  obtain ⟨f, hf⟩ := (mapHomotopyCategory (toNerve C)).map_surjective
    (X := HomotopyCategory.mk d) (Y := HomotopyCategory.mk c) g
  obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom f
  exact ⟨e, hf⟩

end Nerve

/-! ### The topology on the homotopy category -/

section Topology

variable {C : SSet.{u}} [C.Quasicategory]

/-- The Grothendieck topology on `N(hC)` which corresponds to `J`. Both are given by the same
topology on the ordinary category `hC`. -/
@[expose] def nerveTopology (J : InfinityGrothendieckTopology C) :
    InfinityGrothendieckTopology (nerve C.HomotopyCategory) :=
  (infinityGrothendieckTopologyNerveEquiv C.HomotopyCategory).symm
    (infinityGrothendieckTopologyEquivHomotopy C J)

private theorem mem_topology_iff_of_eq {A : Type u} [Category.{v} A] (K : GrothendieckTopology A)
    {a b : A} (h : a = b) (S : Sieve a) : S ∈ K a ↔ S.pullback (eqToHom h.symm) ∈ K b := by
  subst h
  simp

private theorem mem_topology_iff_functorPullback {A B : Type u} [Category.{u} A] [Category.{u} B]
    (E : A ≌ B) (Θ : B ⥤ A) (hE : Θ ⋙ E.functor = 𝟭 B) (K : GrothendieckTopology B) {b : B}
    (T : Sieve (Θ.obj b)) :
    T ∈ (grothendieckTopologyEquivOfEquivalence E).symm K (Θ.obj b) ↔
      T.functorPullback Θ ∈ K b := by
  change Sieve.functorPullback E.inverse (T.pullback (E.unitInv.app _)) ∈ K (E.functor.obj _) ↔ _
  have ha : E.functor.obj (Θ.obj b) = b := Functor.congr_obj hE b
  rw [mem_topology_iff_of_eq K ha]
  refine iff_of_eq (congrArg (· ∈ K b) ?_)
  ext x g
  let i : E.inverse.obj x ≅ Θ.obj x := E.functor.preimageIso
    (E.counitIso.app x ≪≫ eqToIso (Functor.congr_obj hE x).symm)
  have hi : E.inverse.map (g ≫ eqToHom ha.symm) ≫ E.unitInv.app (Θ.obj b) = i.hom ≫ Θ.map g := by
    apply E.functor.map_injective
    have hg := Functor.congr_hom hE g
    dsimp only [Functor.comp_map, Functor.id_map] at hg
    rw [Functor.map_comp _ i.hom, hg, Functor.preimageIso_hom, Functor.map_preimage]
    simp
  change T.arrows (E.inverse.map (g ≫ eqToHom ha.symm) ≫ E.unitInv.app _) ↔ T.arrows (Θ.map g)
  rw [hi]
  refine ⟨fun h ↦ ?_, fun h ↦ T.downward_closed h _⟩
  simpa using T.downward_closed h i.inv

set_option backward.isDefEq.respectTransparency false in
/-- A sieve on `c` is covering for `J` exactly when the corresponding sieve on the image of `c` in
`N(hC)` is covering for `nerveTopology J`. -/
theorem mem_nerveTopology_iff (J : InfinityGrothendieckTopology C) {c : C _⦋0⦌}
    (T : Sieve (HomotopyCategory.mk ((toNerve C).app (op ⦋0⦌) c))) :
    sieveEquivObjectSieve _ T ∈ (nerveTopology J).sieves ((toNerve C).app (op ⦋0⦌) c) ↔
      sieveEquivObjectSieve c (T.functorPullback (X := HomotopyCategory.mk c)
        (mapHomotopyCategory (toNerve C))) ∈ J.sieves c := by
  refine Iff.trans ?_ (mem_topology_iff_functorPullback (nerveEquivalence C)
    (mapHomotopyCategory (toNerve C)) (toNerve_comp_counit C)
    (infinityGrothendieckTopologyEquivHomotopy C J) (b := HomotopyCategory.mk c) T)
  change (sieveEquivObjectSieve _).symm (sieveEquivObjectSieve _ T) ∈
    (grothendieckTopologyEquivOfEquivalence (nerveEquivalence C)).symm
      (infinityGrothendieckTopologyEquivHomotopy C J) (HomotopyCategory.mk _) ↔ _
  rw [OrderIso.symm_apply_apply]
  exact Iff.rfl

end Topology

/-! ### Restriction of presheaves and representable presheaves -/

section Restriction

/-- The canonical morphisms `η c : j(c) ⟶ f^* j(f(c))` of presheaves on `A`, for a functor
`f : A ⟶ B`. They are natural in `c`, and morphisms `j(d) ⟶ f^* F` are the same as morphisms
`j(f(d)) ⟶ F` by composition with `η d`. -/
theorem exists_restrictionUnit {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    (f : A ⟶ B) : ∃ η : ∀ c : A _⦋0⦌,
      (HomotopyCategory.mk (printedYonedaVertex c) : (presheaves A).HomotopyCategory) ⟶
        HomotopyCategory.mk ((restrict f).app (op ⦋0⦌) (printedYonedaVertex (f.app (op ⦋0⦌) c))),
      (∀ {d c : A _⦋0⦌} (e : Edge d c), homMk (yonedaEdge e) ≫ η c =
        η d ≫ homMk ((yonedaEdge (e.map f)).map (restrict f))) ∧
      ∀ (d : A _⦋0⦌) (F : (presheaves B) _⦋0⦌),
        (∀ g : (HomotopyCategory.mk (printedYonedaVertex d) : (presheaves A).HomotopyCategory) ⟶
            HomotopyCategory.mk ((restrict f).app (op ⦋0⦌) F),
          ∃ h : (presheaves B).Edge (printedYonedaVertex (f.app (op ⦋0⦌) d)) F,
            η d ≫ homMk (h.map (restrict f)) = g) ∧
        ∀ h h' : (presheaves B).Edge (printedYonedaVertex (f.app (op ⦋0⦌) d)) F,
          η d ≫ homMk (h.map (restrict f)) = η d ≫ homMk (h'.map (restrict f)) →
            homMk h = homMk h' := by
  obtain ⟨L, hL, -, hY⟩ := exists_presheafRestriction_leftAdjoint f
  change presheaves A ⟶ presheaves B at L
  change IsQuasicategoryLeftAdjoint L (restrict f) at hL
  obtain ⟨adj⟩ := hL.nonempty_adjunction
  change AreHomotopic (C := presheaves B) _ _ at hY
  obtain ⟨α⟩ := hY.nonempty_mapHomotopyCategory_iso
  let a (c : A _⦋0⦌) : (HomotopyCategory.mk (L.app (op ⦋0⦌) (printedYonedaVertex c)) :
      (presheaves B).HomotopyCategory) ≅
        HomotopyCategory.mk (printedYonedaVertex (f.app (op ⦋0⦌) c)) :=
    α.app (HomotopyCategory.mk (X := SSet.uliftFunctor.{u + 1, u}.obj A) (ULift.up c))
  have ha {d c : A _⦋0⦌} (e : Edge d c) :
      (mapHomotopyCategory L).map (homMk (yonedaEdge e)) ≫ (a c).hom =
        (a d).hom ≫ homMk (yonedaEdge (e.map f)) :=
    α.hom.naturality (homMk (Edge.mk (X := SSet.uliftFunctor.{u + 1, u}.obj A) (ULift.up e.edge)
      (congrArg ULift.up e.src_eq) (congrArg ULift.up e.tgt_eq)))
  let P (c : A _⦋0⦌) : (presheaves A).HomotopyCategory :=
    HomotopyCategory.mk (printedYonedaVertex c)
  let P' (c : A _⦋0⦌) : (presheaves B).HomotopyCategory :=
    HomotopyCategory.mk (printedYonedaVertex (f.app (op ⦋0⦌) c))
  let η (c : A _⦋0⦌) : P c ⟶ HomotopyCategory.mk ((restrict f).app (op ⦋0⦌)
      (printedYonedaVertex (f.app (op ⦋0⦌) c))) := adj.homEquiv (P c) (P' c) (a c).hom
  have hη {d : A _⦋0⦌} {F : (presheaves B) _⦋0⦌}
      (h : (presheaves B).Edge (printedYonedaVertex (f.app (op ⦋0⦌) d)) F) :
      η d ≫ homMk (h.map (restrict f)) =
        adj.homEquiv (P d) (HomotopyCategory.mk F) ((a d).hom ≫ homMk h) := by
    have w := adj.homEquiv_naturality_right (X := P d) (a d).hom (homMk h)
    exact w.symm
  refine ⟨η, fun {d c} e ↦ ?_, fun d F ↦ ⟨fun g ↦ ?_, fun h h' w ↦ ?_⟩⟩
  · have w := adj.homEquiv_naturality_left (X' := P d) (X := P c) (homMk (yonedaEdge e)) (a c).hom
    exact (w.symm.trans (congrArg _ (ha e))).trans (hη _).symm
  · obtain ⟨g, rfl⟩ := (adj.homEquiv (P d) (HomotopyCategory.mk F)).surjective g
    obtain ⟨h, hh⟩ := exists_edge_of_homotopyCategory_hom ((a d).inv ≫ g)
    exact ⟨h, (hη h).trans (congrArg _ ((congrArg _ hh).trans (Iso.hom_inv_id_assoc _ _)))⟩
  · exact (cancel_epi (a d).hom).1 ((adj.homEquiv (P d) (HomotopyCategory.mk F)).injective
      ((hη h).symm.trans (w.trans (hη h'))))

private theorem isInfinityTopos_presheaves (C : SSet.{u}) [C.Quasicategory] :
    IsInfinityTopos.{u, u + 1} (presheaves C) :=
  isInfinityTopos_of_iso_presheaves (Iso.refl (presheaves C))

/-- Restriction of presheaves is left exact. -/
theorem isLeftExact_restrict {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory] (f : A ⟶ B) :
    IsLeftExact (restrict f) := by
  obtain ⟨L, hL, -, -⟩ := exists_presheafRestriction_leftAdjoint f
  change presheaves A ⟶ presheaves B at L
  change IsQuasicategoryLeftAdjoint L (restrict f) at hL
  exact hL.isLeftExact_right (isInfinityTopos_presheaves B).admitsFiniteColimits_op

private theorem isMonomorphism_map {X Y : SSet.{u + 1}} [X.Quasicategory] [Y.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) {F : X ⟶ Y} (hF : IsLeftExact F) {x y : X _⦋0⦌}
    {m : Edge x y} (hm : IsMonomorphism m) : IsMonomorphism (m.map F) :=
  hF.isTruncatedMorphism_map (fun K hK d ↦
    have : K.Finite := hK
    admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hX.admitsFiniteColimits_op K d) (-1) m hm

/-- Restriction of presheaves preserves monomorphisms. -/
theorem isMonomorphism_restrict {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory] (f : A ⟶ B)
    {F G : (presheaves B) _⦋0⦌} {m : Edge F G} (hm : IsMonomorphism m) :
    IsMonomorphism (m.map (restrict f)) :=
  isMonomorphism_map (isInfinityTopos_presheaves B) (isLeftExact_restrict f) hm

/-- Restriction of presheaves has a right adjoint, given by right Kan extension. -/
theorem exists_restrict_rightAdjoint {A B : SSet.{u}} (f : A ⟶ B) :
    ∃ R : presheaves A ⟶ presheaves B, IsQuasicategoryLeftAdjoint (restrict f) R ∧
      CoveringSievePlus.IsPointwiseRightExtensionFunctor
        ((SSet.uliftFunctor.{u + 1, u}).map (SSet.opFunctor.map f)) R := by
  let : FunctorToTypes.Small.{u} ((SSet.uliftFunctor.{u + 1, u}).obj A.op) :=
    fun d ↦ small_ulift _
  let : FunctorToTypes.Small.{u} ((SSet.uliftFunctor.{u + 1, u}).obj B.op) :=
    fun d ↦ small_ulift _
  exact CoveringSievePlus.exists_rightExtension_spaces _

/-- A right adjoint of the restriction of presheaves is the direct image of a geometric morphism. -/
theorem isGeometricMorphism_of_restrict {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    {f : A ⟶ B} {R : presheaves A ⟶ presheaves B}
    (hR : IsQuasicategoryLeftAdjoint (restrict f) R) : IsGeometricMorphism R :=
  ⟨restrict f, hR, isLeftExact_restrict f⟩

/-- Representable presheaves on the nerve of an ordinary category are discrete. -/
theorem isTruncatedObject_printedYonedaVertex_nerve {A : Type u} [SmallCategory A]
    (a : (nerve A) _⦋0⦌) :
    IsTruncatedObject (C := presheaves (nerve A)) 0 (printedYonedaVertex a) := by
  obtain ⟨g, hg⟩ := (functionSpaceVertexEquiv (SSet.uliftFunctor.{u + 1, u}.obj (nerve A).op)
    spaces.{u}).surjective (printedYonedaVertex a)
  have hA : ∀ x y : (nerve A) _⦋0⦌, IsHomotopyTruncated 0 (rightMappingSpace x y) := by
    have h : (∃ (D : SSet.{u}) (f : D ⟶ nerve A), IsNCategory 1 D ∧
        SimplicialMap.IsCategoricalEquivalence f) ↔ ∀ x y : (nerve A) _⦋0⦌,
          IsHomotopyTruncated (1 - 1) (rightMappingSpace x y) :=
      (tfae_categoricalEquivalence_isNCategory (C := nerve A) (n := 1) (by norm_num)).out 2 3
    exact h.1 ⟨nerve A, 𝟙 _, isNCategory_one_nerve A, .of_isIso _⟩
  have h := isTruncatedObject_functionSpaceVertexEquiv g fun x ↦ by
    have h := isTruncatedObject_value_printedYonedaVertex hA (opObjEquiv x.down) a
    rw [← hg, eval_functionSpaceVertex] at h
    exact h
  rw [hg] at h
  exact h

/-- **Subobjects of representable presheaves are pulled back from the homotopy category.** Let
`m : U ⟶ j(c)` be a monomorphism of presheaves on `C`, and let `m' : U' ⟶ j(θ(c))` be a monomorphism
of presheaves on `N(hC)`, where `θ : C ⟶ N(hC)`. If they correspond to the same sieve, then `m` is
the base change of `θ^* m'` along an effective epimorphism `q : j(c) ⟶ θ^* j(θ(c))`. -/
theorem exists_isPullbackSquare_restrict {C : SSet.{u}} [C.Quasicategory] {c : C _⦋0⦌}
    {U : (presheaves C) _⦋0⦌} {m : Edge U (printedYonedaVertex c)} (hm : IsMonomorphism m)
    {U' : (presheaves (nerve C.HomotopyCategory)) _⦋0⦌}
    {m' : Edge U' (printedYonedaVertex ((toNerve C).app (op ⦋0⦌) c))} (hm' : IsMonomorphism m')
    (h : ∀ (d : C _⦋0⦌) (e : Edge d c), (∃ k, k ≫ homMk m = homMk (yonedaEdge e)) ↔
      ∃ k, k ≫ homMk m' = homMk (yonedaEdge (e.map (toNerve C)))) :
    ∃ (Q : (presheaves C) _⦋0⦌) (n : Edge Q (printedYonedaVertex c))
      (r : Edge Q ((restrict (toNerve C)).app (op ⦋0⦌) U'))
      (q : Edge (printedYonedaVertex c)
        ((restrict (toNerve C)).app (op ⦋0⦌) (printedYonedaVertex ((toNerve C).app (op ⦋0⦌) c))))
      (s : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ presheaves C)
      (φ : (HomotopyCategory.mk U : (presheaves C).HomotopyCategory) ≅ HomotopyCategory.mk Q),
      IsPullbackSquare s ∧ IsSquareWithSides s n r q (m'.map (restrict (toNerve C))) ∧
        IsEffectiveEpimorphism q ∧ φ.hom ≫ homMk n = homMk m := by
  have hP := (isInfinityTopos_presheaves C).connectivityAmbient
  obtain ⟨η, hη, hη'⟩ := exists_restrictionUnit (toNerve C)
  obtain ⟨q, hq⟩ := exists_edge_of_homotopyCategory_hom (η c)
  change (presheaves C).Edge (printedYonedaVertex c) ((restrict (toNerve C)).app (op ⦋0⦌)
    (printedYonedaVertex ((toNerve C).app (op ⦋0⦌) c))) at q
  change homMk q = η c at hq
  obtain ⟨Q, n, r, s, hs, hs'⟩ := exists_isPullbackSquare_isSquareWithSides
    hP.isCartesianFibration q (m'.map (restrict (toNerve C)))
  have hn : IsMonomorphism n := hs.isTruncatedMorphism_left hs'
    (isMonomorphism_restrict _ hm')
  have hsq : homMk n ≫ homMk q = homMk r ≫ homMk (m'.map (restrict (toNerve C))) :=
    homMk_comp_eq_of_square hs'.left hs'.top hs'.bottom hs'.right
  -- Composition of edges is preserved by the restriction functor.
  have hmap {x y z : (presheaves (nerve C.HomotopyCategory)) _⦋0⦌} {a : Edge x y} {b : Edge y z}
      {t : Edge x z} (h : homMk a ≫ homMk b = homMk t) :
      homMk (a.map (restrict (toNerve C))) ≫ homMk (b.map (restrict (toNerve C))) =
        homMk (t.map (restrict (toNerve C))) :=
    ((mapHomotopyCategory (restrict (toNerve C))).map_comp _ _).symm.trans
      (congrArg (mapHomotopyCategory (restrict (toNerve C))).map h)
  have hq' : IsEffectiveEpimorphism q := isEffectiveEpimorphism_of_yoneda_lift q fun d g ↦ by
    obtain ⟨t, rfl⟩ := (hη' d _).1 g
    obtain ⟨e', he'⟩ := exists_homMk_yonedaEdge_eq (homMk t)
    obtain ⟨e, he⟩ := exists_homMk_map_toNerve (homMk e')
    refine ⟨homMk (yonedaEdge e), ?_⟩
    rw [hq, hη e]
    exact congrArg (η d ≫ ·) (congrArg (mapHomotopyCategory (restrict (toNerve C))).map
      ((homMk_yonedaEdge_eq_of_homMk_eq he).trans he'))
  obtain ⟨φ, hφ⟩ := exists_iso_of_forall_iff hm hn fun d g ↦ by
    obtain ⟨e, rfl⟩ := exists_homMk_yonedaEdge_eq g
    refine (h d e).trans ⟨?_, ?_⟩
    · rintro ⟨k, hk⟩
      obtain ⟨k, rfl⟩ := exists_edge_of_homotopyCategory_hom k
      obtain ⟨l, hl, -⟩ := hs.exists_hom hs'.left hs'.top hs'.bottom hs'.right
        (homMk (yonedaEdge e)) (η d ≫ homMk (k.map (restrict (toNerve C)))) (by
          rw [hq, hη e, Category.assoc]
          exact congrArg (η d ≫ ·) (hmap hk).symm)
      exact ⟨l, hl⟩
    · rintro ⟨k, hk⟩
      obtain ⟨t, ht⟩ := (hη' d _).1 (k ≫ homMk r)
      obtain ⟨t', ht'⟩ := exists_edge_of_homotopyCategory_hom (homMk t ≫ homMk m')
      refine ⟨homMk t, ht'.symm.trans ((hη' d _).2 t' _ ?_)⟩
      refine (congrArg (η d ≫ ·) (hmap ht'.symm).symm).trans ?_
      refine Eq.trans ?_ (hη e)
      rw [← hq, ← hk, Category.assoc, hsq, ← Category.assoc, ← Category.assoc, ht]
  exact ⟨Q, n, r, q, s, φ, hs, hs', hq', hφ⟩

end Restriction

/-! ### Functors with values in sheaves -/

section Sheaves

private theorem isMonomorphism_of_edge_eq {X : SSet.{u}} [X.Quasicategory] {a b a' b' : X _⦋0⦌}
    {e : Edge a b} {e' : Edge a' b'} (h : e.edge = e'.edge) (he : IsMonomorphism e) :
    IsMonomorphism e' := by
  obtain rfl : a = a' := e.src_eq.symm.trans ((congrArg _ h).trans e'.src_eq)
  obtain rfl : b = b' := e.tgt_eq.symm.trans ((congrArg _ h).trans e'.tgt_eq)
  exact Edge.ext h ▸ he

private theorem isIso_homMk_iff_of_edge_eq {X : SSet.{u}} {a b a' b' : X _⦋0⦌}
    {e : Edge a b} {e' : Edge a' b'} (h : e.edge = e'.edge) :
    IsIso (homMk e) ↔ IsIso (homMk e') := by
  obtain rfl : a = a' := e.src_eq.symm.trans ((congrArg _ h).trans e'.src_eq)
  obtain rfl : b = b' := e.tgt_eq.symm.trans ((congrArg _ h).trans e'.tgt_eq)
  rw [Edge.ext h]

set_option backward.isDefEq.respectTransparency false in
open LocalEquivalences in
private theorem isEquivalenceEdge_representedEdge_iff {X : SSet.{u}} [X.Quasicategory]
    {a b : X _⦋0⦌} (e : Edge a b) (z : X _⦋0⦌) :
    IsEquivalenceEdge (representedEdge z (SSet.yonedaEquiv.symm e.edge)) ↔
      IsIso (homotopyHomPrecompose (homotopyEnrichmentEdge e)
        (SimplicialMap.homotopyEnrichmentVertex X z)) := by
  let f := SSet.yonedaEquiv.symm e.edge
  have step {a' b' : X _⦋0⦌} (e' : Edge a' b')
      (ha : f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = a')
      (hb : f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = b')
      (he' : (edgeOfSimplicialMap f).edge = e'.edge) :
      IsEquivalenceEdge (representedEdge z f) ↔ IsIso (homotopyHomPrecompose
        (homotopyEnrichmentEdge e') (SimplicialMap.homotopyEnrichmentVertex X z)) := by
    subst a' b'
    rw [← Edge.ext he', homotopyEnrichmentEdge_raw,
      ← isIso_nativePrecomposition_iff_representedEdge]
    exact isIso_nativePrecomposition_iff_isIso_eHomWhiskerRight z f
  exact step e (edgeMap_source e) (edgeMap_target e) (Equiv.apply_symm_apply _ _)

open LocalEquivalences in
/-- Let `F` be left adjoint to `G`. All objects `G(y)` are local for a class `W` of morphisms
exactly when `F` inverts the morphisms of `W`. -/
theorem forall_isLocal_iff {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory] {F : X ⟶ Y}
    {G : Y ⟶ X} (adj : IsQuasicategoryLeftAdjoint F G) (W : Set ((Δ[1] : SSet.{u}) ⟶ X)) :
    (∀ y : Y _⦋0⦌, IsLocal W (G.app (op ⦋0⦌) y)) ↔
      ∀ w ∈ W, IsIso (homMk ((edgeOfMap w).map F)) := by
  have key (w : (Δ[1] : SSet.{u}) ⟶ X) : IsIso (homMk ((edgeOfMap w).map F)) ↔
      ∀ y : Y _⦋0⦌, IsEquivalenceEdge (representedEdge (G.app (op ⦋0⦌) y) w) := by
    refine (LocalizationLeftAdjoints.isIso_map_edge_iff_preHom_rightAdjoint adj
      (edgeOfMap w)).trans (forall_congr' fun y ↦ ?_)
    refine (isEquivalenceEdge_representedEdge_iff (edgeOfMap w) _).symm.trans ?_
    exact iff_of_eq (congrArg (fun w ↦ IsEquivalenceEdge (representedEdge _ w))
      (Equiv.symm_apply_apply SSet.yonedaEquiv w))
  simp only [key]
  exact ⟨fun h w hw y ↦ h y w hw, fun h y w hw ↦ h w hw y⟩

variable {C : SSet.{u}} [C.Quasicategory]

/-- A functor takes values in sheaves exactly when its values are local. -/
private theorem forall_isLocal_iff_range_le (J : InfinityGrothendieckTopology C) {Y : SSet.{u + 1}}
    (p : Y ⟶ presheaves C) :
    (∀ y : Y _⦋0⦌, LocalEquivalences.IsLocal (SiteSheaves.coveringSubobjectMaps J)
      (p.app (op ⦋0⦌) y)) ↔ Subcomplex.range p ≤ SiteSheaves.sheavesOnSite J :=
  ⟨fun h ↦ range_le_fullSubcategory_of_vertices _ _ h,
    fun h y ↦ (SiteSheaves.mem_sheavesOnSite_iff J _).1 (h _ ⟨y, rfl⟩)⟩

/-- A left exact left adjoint `L` of `p` inverts a monomorphism `m` corresponding to a covering
sieve `T` on `c`, for all such `m`, exactly when `p` takes values in sheaves. -/
theorem range_le_sheavesOnSite_iff (J : InfinityGrothendieckTopology C) {Y : SSet.{u + 1}}
    [Y.Quasicategory] {L : presheaves C ⟶ Y} {p : Y ⟶ presheaves C}
    (adj : IsQuasicategoryLeftAdjoint L p) :
    Subcomplex.range p ≤ SiteSheaves.sheavesOnSite J ↔
      ∀ (c : C _⦋0⦌) (T : Sieve (HomotopyCategory.mk c)), sieveEquivObjectSieve c T ∈ J.sieves c →
        ∀ (U : (presheaves C) _⦋0⦌) (m : Edge U (printedYonedaVertex c)), IsMonomorphism m →
          (∀ (d : C _⦋0⦌) (e : Edge d c), T.arrows (homMk e) ↔
            ∃ k, k ≫ homMk m = homMk (yonedaEdge e)) → IsIso (homMk (m.map L)) := by
  rw [← forall_isLocal_iff_range_le, forall_isLocal_iff adj]
  constructor
  · intro h c T hT U m hm hTm
    have hw : (edgeOfMap (SSet.yonedaEquiv.symm m.edge)).edge = m.edge := Equiv.apply_symm_apply _ _
    refine (isIso_homMk_iff_of_edge_eq (e := (edgeOfMap _).map L) (e' := m.map L)
      (congrArg (L.app (op ⦋1⦌)) hw)).1
      (h _ ⟨?_, c, _, hT, (correspondsToSieve_iff T m).2 hTm⟩)
    exact isMonomorphism_of_edge_eq hw.symm hm
  · rintro h w ⟨hw, c, T, hT, hTw⟩
    obtain ⟨T, rfl⟩ := (sieveEquivObjectSieve c).surjective T
    let m : Edge (edgeVertex w 0) (printedYonedaVertex c) := (edgeOfMap w).ofEq rfl hTw.1
    have hm : SSet.yonedaEquiv.symm m.edge = w := Equiv.symm_apply_apply SSet.yonedaEquiv w
    refine (isIso_homMk_iff_of_edge_eq (e := (edgeOfMap w).map L) (e' := m.map L) rfl).2
      (h c T hT _ m
      (isMonomorphism_of_edge_eq (e := edgeOfMap w) rfl hw) ((correspondsToSieve_iff T m).1 ?_))
    rwa [hm]

/-- **Comparison of covering monomorphisms.** Let `L : P(C) ⟶ Y` be a left exact left adjoint with
values in an ∞-topos. Let the monomorphisms `m : U ⟶ j(c)` and `m' : U' ⟶ j(θ(c))` correspond to the
same sieve, where `θ : C ⟶ N(hC)`. Then `L` inverts `m` exactly when it inverts `θ^* m'`. -/
theorem isIso_map_iff_isIso_map_restrict {Y : SSet.{u + 1}} (hY : IsInfinityTopos.{u, u + 1} Y)
    {L : presheaves C ⟶ Y} {p : Y ⟶ presheaves C} (adj : IsQuasicategoryLeftAdjoint L p)
    (hL : IsLeftExact L) {c : C _⦋0⦌}
    {U : (presheaves C) _⦋0⦌} {m : Edge U (printedYonedaVertex c)} (hm : IsMonomorphism m)
    {U' : (presheaves (nerve C.HomotopyCategory)) _⦋0⦌}
    {m' : Edge U' (printedYonedaVertex ((toNerve C).app (op ⦋0⦌) c))} (hm' : IsMonomorphism m')
    (h : ∀ (d : C _⦋0⦌) (e : Edge d c), (∃ k, k ≫ homMk m = homMk (yonedaEdge e)) ↔
      ∃ k, k ≫ homMk m' = homMk (yonedaEdge (e.map (toNerve C)))) :
    IsIso (homMk (m.map L)) ↔ IsIso (homMk ((m'.map (restrict (toNerve C))).map L)) := by
  have hC := hY.connectivityAmbient
  let : Y.Quasicategory := hC.quasicategory
  obtain ⟨Q, n, r, q, s, φ, hs, hs', hq, hφ⟩ := exists_isPullbackSquare_restrict hm hm' h
  have hn : IsMonomorphism n := hs.isTruncatedMorphism_left hs'
    (isMonomorphism_restrict _ hm')
  have hsL : IsPullbackSquare (s ≫ L) := by
    have h := hL.isLimitDiagram_postcomp (inferInstance : (Λ[2, 2] : SSet.{u + 1}).Finite) hs
    rwa [Category.assoc] at h
  have aux {a b : (presheaves C) _⦋0⦌} {f : Edge a b} {g : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1] ⊗ Δ[1]}
      (h : SSet.yonedaEquiv.symm f.edge = g ≫ s) :
      SSet.yonedaEquiv.symm (f.map L).edge = g ≫ s ≫ L := by
    rw [← Category.assoc, ← h, SSet.yonedaEquiv_symm_comp]
    rfl
  have hsL' : IsSquareWithSides (s ≫ L) (n.map L) (r.map L) (q.map L)
      ((m'.map (restrict (toNerve C))).map L) :=
    ⟨aux hs'.left, aux hs'.top, aux hs'.bottom, aux hs'.right⟩
  have hiso {x y : (presheaves C) _⦋0⦌} {f : Edge x y} (hf : IsMonomorphism f) :
      IsIso (homMk (f.map L)) ↔ IsNConnective 0 (f.map L) :=
    ⟨fun h ↦ isNConnective_of_isIso _ h 0, fun h ↦
      ((isNConnective_zero_iff _).1 h).isIso_of_isTruncatedMorphism hC.exists_isInfinityColimit
        (isMonomorphism_map (isInfinityTopos_presheaves C) hL hf) (𝟙 _) (Category.id_comp _)⟩
  have hmn : IsIso (homMk (m.map L)) ↔ IsIso (homMk (n.map L)) := by
    have hφL : (mapHomotopyCategory L).map φ.hom ≫ homMk (n.map L) = homMk (m.map L) :=
      ((mapHomotopyCategory L).map_comp φ.hom (homMk n)).symm.trans
        (congrArg (mapHomotopyCategory L).map hφ)
    rw [← hφL]
    exact isIso_comp_left_iff ((mapHomotopyCategory L).map φ.hom) (homMk (n.map L))
  rw [hmn, hiso hn, hiso (isMonomorphism_restrict _ hm')]
  exact hC.isNConnective_iff_of_isPullbackSquare hsL hsL'
    (adj.isEffectiveEpimorphism_map hL hq)

/-- **The universal property in HTT Remark 7.2.1.16, on functors.** Let `R : P(C) ⟶ P(N(hC))` be
right adjoint to restriction along `C ⟶ N(hC)`, and let `p : Y ⟶ P(C)` be the direct image of a
geometric morphism, where `Y` is an ∞-topos. Then `p` takes values in `Shv(C)` if and only if
`p ≫ R` takes values in `Shv(N(hC))`. -/
theorem range_le_sheavesOnSite_iff_comp (J : InfinityGrothendieckTopology C) {Y : SSet.{u + 1}}
    (hY : IsInfinityTopos.{u, u + 1} Y) {p : Y ⟶ presheaves C} (hp : IsGeometricMorphism p)
    {R : presheaves C ⟶ presheaves (nerve C.HomotopyCategory)}
    (hR : IsQuasicategoryLeftAdjoint (restrict (toNerve C)) R) :
    Subcomplex.range p ≤ SiteSheaves.sheavesOnSite J ↔
      Subcomplex.range (p ≫ R) ≤ SiteSheaves.sheavesOnSite (nerveTopology J) := by
  obtain ⟨L, adj, hL⟩ := hp
  let : Y.Quasicategory := hY.connectivityAmbient.quasicategory
  rw [range_le_sheavesOnSite_iff J adj, range_le_sheavesOnSite_iff (nerveTopology J)
    (isQuasicategoryLeftAdjoint_comp _ _ _ _ hR adj)]
  have := (full_faithful_toNerve C).1
  have := (full_faithful_toNerve C).2
  constructor
  · intro h c' T' hT' U' m' hm' hTm'
    obtain ⟨c, rfl⟩ := toNerve_vertex_surjective C c'
    obtain ⟨U, m, hm, hTm⟩ := exists_isMonomorphism_forall_iff
      (T'.functorPullback (X := HomotopyCategory.mk c) (mapHomotopyCategory (toNerve C)))
    exact (isIso_map_iff_isIso_map_restrict hY adj hL hm hm' fun d e ↦
      (hTm d e).symm.trans (hTm' _ (e.map (toNerve C)))).1
        (h c _ ((mem_nerveTopology_iff J T').1 hT') U m hm hTm)
  · intro h c T hT U m hm hTm
    let T' : Sieve (HomotopyCategory.mk ((toNerve C).app (op ⦋0⦌) c)) :=
      T.functorPushforward (mapHomotopyCategory (toNerve C))
    have hT' : T'.functorPullback (X := HomotopyCategory.mk c) (mapHomotopyCategory (toNerve C)) =
        T := (Sieve.fullyFaithfulFunctorGaloisCoinsertion (mapHomotopyCategory (toNerve C))
          (HomotopyCategory.mk c)).u_l_eq T
    obtain ⟨U', m', hm', hTm'⟩ := exists_isMonomorphism_forall_iff T'
    refine (isIso_map_iff_isIso_map_restrict hY adj hL hm hm' fun d e ↦
      (hTm d e).symm.trans (Iff.trans ?_ (hTm' _ (e.map (toNerve C))))).2
        (h _ T' ((mem_nerveTopology_iff J T').2 (hT'.symm ▸ hT)) U' m' hm' hTm')
    exact iff_of_eq (congrArg (fun S : Sieve (HomotopyCategory.mk c) ↦ S.arrows (homMk e)) hT'.symm)

/-- The restrictions to `C` of the monomorphisms of presheaves on `N(hC)` corresponding to covering
sieves. By `isTruncatedObject_of_mem_discreteCoveringMaps` they are morphisms between discrete
presheaves. -/
@[expose] def discreteCoveringMaps (J : InfinityGrothendieckTopology C) :
    Set ((Δ[1] : SSet.{u + 1}) ⟶ presheaves C) :=
  (· ≫ restrict (toNerve C)) '' SiteSheaves.coveringSubobjectMaps (nerveTopology J)

/-- The morphisms in `discreteCoveringMaps J` are monomorphisms between discrete presheaves. -/
theorem isTruncatedObject_of_mem_discreteCoveringMaps {J : InfinityGrothendieckTopology C}
    {w : (Δ[1] : SSet.{u + 1}) ⟶ presheaves C} (hw : w ∈ discreteCoveringMaps J) :
    IsMonomorphism (edgeOfMap w) ∧ IsTruncatedObject 0 (edgeVertex w 0) ∧
      IsTruncatedObject 0 (edgeVertex w 1) := by
  obtain ⟨w, ⟨hw, c, T, -, hT⟩, rfl⟩ := hw
  have hN := isInfinityTopos_presheaves (nerve C.HomotopyCategory)
  have hlim (K : SSet.{u + 1}) (hK : K.Finite) (d : K ⟶ presheaves (nerve C.HomotopyCategory)) :
      ∃ c, IsInfinityLimit d c :=
    admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hN.admitsFiniteColimits_op K d
  have h₁ : IsTruncatedObject 0 (edgeVertex w 1) :=
    hT.1 ▸ isTruncatedObject_printedYonedaVertex_nerve c
  have h₀ : IsTruncatedObject 0 (edgeVertex w 0) :=
    (isTruncatedObject_source_iff_isTruncatedMorphism h₁ (edgeOfMap w)).2
      (hw.mono (by norm_num))
  have hF := isLeftExact_restrict (toNerve C)
  exact ⟨isMonomorphism_of_edge_eq (e := (edgeOfMap w).map (restrict (toNerve C))) rfl
      (isMonomorphism_map hN hF hw),
    hF.isTruncatedObject_map hlim 0 h₀, hF.isTruncatedObject_map hlim 0 h₁⟩

/-- **The localizing morphisms in HTT Remark 7.2.1.16.** Let `L` be the inverse image of a geometric
morphism from an ∞-topos to `P(C)`. Then `L` inverts the monomorphisms corresponding to covering
sieves of `J` exactly when it inverts the morphisms `discreteCoveringMaps J` between discrete
presheaves. -/
theorem forall_isIso_map_coveringSubobjectMaps_iff (J : InfinityGrothendieckTopology C)
    {Y : SSet.{u + 1}} (hY : IsInfinityTopos.{u, u + 1} Y) {L : presheaves C ⟶ Y}
    {p : Y ⟶ presheaves C} (adj : IsQuasicategoryLeftAdjoint L p) (hL : IsLeftExact L) :
    (∀ w ∈ SiteSheaves.coveringSubobjectMaps J, IsIso (homMk ((edgeOfMap w).map L))) ↔
      ∀ w ∈ discreteCoveringMaps J, IsIso (homMk ((edgeOfMap w).map L)) := by
  let : Y.Quasicategory := hY.connectivityAmbient.quasicategory
  obtain ⟨R, hR, -⟩ := exists_restrict_rightAdjoint (toNerve C)
  have hadj := isQuasicategoryLeftAdjoint_comp _ _ _ _ hR adj
  rw [← forall_isLocal_iff adj, discreteCoveringMaps, Set.forall_mem_image]
  refine Iff.trans ?_ ((forall_isLocal_iff hadj _).trans (forall₂_congr fun w _ ↦
    isIso_homMk_iff_of_edge_eq rfl))
  exact ((forall_isLocal_iff_range_le J p).trans
    (range_le_sheavesOnSite_iff_comp J hY ⟨L, adj, hL⟩ hR)).trans
      (forall_isLocal_iff_range_le (nerveTopology J) (p ≫ R)).symm

end Sheaves

end

end HigherToposTheory.HomotopyCategorySheaves
