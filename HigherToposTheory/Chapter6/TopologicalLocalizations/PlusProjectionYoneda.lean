module

public import HigherToposTheory.Chapter6.TopologicalLocalizations.PlusUnitPointwise

import all HigherToposTheory.Chapter6.TopologicalLocalizations.PlusUnitPointwise
import all HigherToposTheory.Chapter6.SheafPlusUnit
import all HigherToposTheory.Chapter6.SheafPlusIdentityCounit
import all HigherToposTheory.Chapter6.SheafPlusCounitMate
import all HigherToposTheory.Chapter6.YonedaPointClasses
import all HigherToposTheory.Chapter6.TopologicalLocalizations.DiscreteSheafTest

/-!
# The values of `π_*` through the counit of `π^* ⊣ π_*`

In the plus construction `F† = ρ_! π_* e^* F` (HTT Construction 6.2.2.9) write `π : C⁺ ⟶ Cov(C)`
for the sieve projection and `e : C⁺ ⟶ C` for the source. This file describes the components of
the values of `π_*` by the Yoneda lemma on `Cov(C)` and the adjunction `π^* ⊣ π_*`, using the same
counit `ε` as the comparison `α : s^* π_* e^* F ⟶ F` (`maximalCoverComparison`). So no comparison
of two adjunction structures (no automorphism `θ`) is needed.

- `CoveringSievePlus.bijective_projectionCounit`: `g ↦ ε_G ∘ π^*(g)` is a bijection
  `[X, π_* G] ≃ [π^* X, G]` of homotopy classes.
- `CoveringSievePlus.projectionValueEquiv`: `π₀ (π_* G)(y) ≃ [π^* j(y), G]`, natural in `G`
  (`projectionValueEquiv_naturality`) and in `y` (`projectionValueEquiv_kanRestriction`).
- `CoveringSievePlus.yonedaClass_identityPlusYoneda_comp` and
  `CoveringSievePlus.mapπ₀_projectionCounit_identityPlusVertex`: at the maximal cover `s(c)`,
  restricting along `κ_c : j(s⁺(c)) ⟶ π^* j(s(c))` (the identity of `s(c)` at the identity-arrow
  vertex `s⁺(c)`) recovers `α`.
- `CoveringSievePlus.pointLiftsAlong_of_factorization` and
  `CoveringSievePlus.plusUnitFactors_of_factorization`: the local lifting condition
  `PointLiftsAlong`, hence `PlusUnitFactors J`, follows from a factorization statement in the
  homotopy category of `P(C⁺)` that mentions neither `π_*` nor `α`: the map
  `π^* j(c, T) ⟶ π^* j(s(c)) ⟶ e^* j(c)` given by `ε` and the canonical point factors through
  `e^*(i) : e^* U_R ⟶ e^* j(c)`. That factorization is not proved here.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

local notation "ho" => SSet.HomotopyCategory.homMk

namespace CoveringSievePlus

variable {C : SSet.{u}} [C.Quasicategory] (J : InfinityGrothendieckTopology C)

/-- The component at `G` of the counit `π^* π_* ⟶ 𝟙` of `π^* ⊣ π_*` used by the comparison
`α` (`maximalCoverComparison`). -/
def projectionCounitEdge (G : (presheaves (plusSite J)) _⦋0⦌) :
    Edge ((projectionRightExtension J ≫ projectionRestriction J).app (op ⦋0⦌) G) G :=
  Edge.ofSimplicialObjectHomotopy (projectionAdjunctionCounit J).toSimplicialObjectHomotopy G

omit [C.Quasicategory] in
set_option backward.isDefEq.respectTransparency false in
/-- The counit of an adjunction whose opposite unit is universal is universal. -/
private theorem bijective_counit_of_opUnit {P Q : SSet.{u + 1}} [P.Quasicategory]
    [Q.Quasicategory] [P.op.Quasicategory] [Q.op.Quasicategory] {f : Q ⟶ P} {g : P ⟶ Q}
    (η : AdjunctionUnitTransformation (opFunctor.map g) (opFunctor.map f)) (hη : η.IsUnit)
    (X : Q _⦋0⦌) (G : P _⦋0⦌) (c : Edge (f.app (op ⦋0⦌) (g.app (op ⦋0⦌) G)) G)
    (hc : opEdge c = η.component (opObjEquiv.symm G)) :
    Function.Bijective (fun k : HomotopyCategory.mk X ⟶ HomotopyCategory.mk (g.app (op ⦋0⦌) G) ↦
      (mapHomotopyCategory f).map k ≫ ho c) := by
  have hb := isUnit_bijective η hη (opObjEquiv.symm G) (opObjEquiv.symm X)
  have compatible {a : Edge X (g.app (op ⦋0⦌) G)} {e : Edge (f.app (op ⦋0⦌) X) G}
      (t : Edge.CompStruct (a.map f) c e) :
      ho (η.component (opObjEquiv.symm G)) ≫
        (mapHomotopyCategory (opFunctor.map f)).map (ho (opEdge a)) = ho (opEdge e) := by
    rw [mapHomotopyCategory_map_homMk, ← opEdge_map_eq, ← hc]
    exact HomotopyCategory.homMk_comp_homMk (opCompStruct t)
  have hcomp (a : Edge X (g.app (op ⦋0⦌) G)) :
      ∃ e : Edge (f.app (op ⦋0⦌) X) G, Nonempty (Edge.CompStruct (a.map f) c e) := by
    obtain ⟨⟨e, t⟩⟩ := Truncated.Quasicategory₂.fill21 (a.map f).toTruncated c.toTruncated
    exact ⟨Edge.ofTruncated e, ⟨Edge.CompStruct.ofTruncated t⟩⟩
  constructor
  · intro k k' h
    obtain ⟨a, rfl⟩ := exists_edge_of_homotopyCategory_hom k
    obtain ⟨b, rfl⟩ := exists_edge_of_homotopyCategory_hom k'
    obtain ⟨ea, ⟨ta⟩⟩ := hcomp a
    obtain ⟨eb, ⟨tb⟩⟩ := hcomp b
    dsimp only at h
    rw [mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk,
      HomotopyCategory.homMk_comp_homMk ta, HomotopyCategory.homMk_comp_homMk tb] at h
    apply (homMk_opEdge_eq_iff _ _).1
    apply hb.1
    exact (compatible ta).trans (((homMk_opEdge_eq_iff _ _).2 h).trans (compatible tb).symm)
  · intro k
    obtain ⟨b, rfl⟩ := exists_edge_of_homotopyCategory_hom k
    obtain ⟨φ, hφ⟩ := hb.2 (ho (opEdge b))
    obtain ⟨φ, rfl⟩ := exists_edge_of_homotopyCategory_hom φ
    change Edge (X := Q.op) (opObjEquiv.symm (g.app (op ⦋0⦌) G)) (opObjEquiv.symm X) at φ
    obtain ⟨a, rfl⟩ := opEdge_surjective _ _ φ
    obtain ⟨ea, ⟨ta⟩⟩ := hcomp a
    refine ⟨ho a, ?_⟩
    dsimp only
    rw [mapHomotopyCategory_map_homMk, HomotopyCategory.homMk_comp_homMk ta]
    exact (homMk_opEdge_eq_iff _ _).1 ((compatible ta).symm.trans hφ)

/-- **The counit of `π^* ⊣ π_*` is universal** in the homotopy categories: for presheaves `X` on
`Cov(C)` and `G` on `C⁺`, `g ↦ ε_G ∘ π^*(g)` is a bijection `[X, π_* G] ≃ [π^* X, G]`. -/
theorem bijective_projectionCounit (X : (presheaves (covInfinityCat J)) _⦋0⦌)
    (G : (presheaves (plusSite J)) _⦋0⦌) :
    Function.Bijective (fun g : HomotopyCategory.mk (X := presheaves (covInfinityCat J)) X ⟶
        HomotopyCategory.mk ((projectionRightExtension J).app (op ⦋0⦌) G) ↦
      (mapHomotopyCategory (projectionRestriction J)).map g ≫ ho (projectionCounitEdge J G)) := by
  let : (presheaves (plusSite J)).op.Quasicategory := quasicategory_op
  let : (presheaves (covInfinityCat J)).op.Quasicategory := quasicategory_op
  obtain ⟨η, hη, heq⟩ := projectionAdjunctionCounit_oppositeUnit J
  exact bijective_counit_of_opUnit η hη X G (projectionCounitEdge J G)
    (Edge.ext (counit_oppositeComponent J G η heq))

omit [C.Quasicategory] in
private theorem map_comp_comp_eq {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟] (F : 𝒞 ⥤ 𝒟) {a b c : 𝒞}
    (u : a ⟶ b) (v : b ⟶ c) {d e : 𝒟} (w : F.obj c ⟶ d) (x : F.obj b ⟶ e) (y : e ⟶ d)
    (h : F.map v ≫ w = x ≫ y) : F.map (u ≫ v) ≫ w = (F.map u ≫ x) ≫ y := by
  rw [F.map_comp, Category.assoc, h, Category.assoc]

omit [C.Quasicategory] in
private theorem map_comp_comp_eq' {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟] (F : 𝒞 ⥤ 𝒟) {a b c : 𝒞}
    (u : a ⟶ b) (v : b ⟶ c) {d : 𝒟} (w : F.obj c ⟶ d) (x : F.obj a ⟶ F.obj b)
    (h : F.map u = x) : F.map (u ≫ v) ≫ w = x ≫ F.map v ≫ w := by
  rw [F.map_comp, Category.assoc, h]

omit [C.Quasicategory] in
private theorem assoc_congr {𝒞 : Type*} [Category 𝒞] {a b c d : 𝒞} (κ : a ⟶ b) (m m' : b ⟶ c)
    (n : c ⟶ d) (h : m = m') : κ ≫ m ≫ n = (κ ≫ m') ≫ n := by
  rw [h, Category.assoc]

omit [C.Quasicategory] in
/-- The components of a strict homotopy form a natural transformation on homotopy classes. -/
private theorem homotopyComponent_naturality {X Y : SSet.{u + 1}} {f₀ f₁ : X ⟶ Y}
    (h : SSet.Homotopy f₀ f₁) {a b : X _⦋0⦌} (e : Edge a b) :
    ho (e.map f₀) ≫ ho (Edge.ofSimplicialObjectHomotopy h.toSimplicialObjectHomotopy b) =
      ho (Edge.ofSimplicialObjectHomotopy h.toSimplicialObjectHomotopy a) ≫ ho (e.map f₁) :=
  (HomotopyCategory.homMk_comp_homMk
    (Edge.CompStruct.ofSimplicialObjectHomotopy h.toSimplicialObjectHomotopy e)).trans
    (HomotopyCategory.homMk_comp_homMk
      (Edge.CompStruct.ofSimplicialObjectHomotopy' h.toSimplicialObjectHomotopy e)).symm

/-- **Naturality of the counit** `ε : π^* π_* ⟶ 𝟙` in the homotopy category of `P(C⁺)`. -/
theorem projectionCounit_naturality {G' G : (presheaves (plusSite J)) _⦋0⦌} (p : Edge G' G) :
    ho ((p.map (projectionRightExtension J)).map (projectionRestriction J)) ≫
        ho (projectionCounitEdge J G) =
      ho (projectionCounitEdge J G') ≫ ho p :=
  homotopyComponent_naturality (projectionAdjunctionCounit J) p

attribute [local instance] quasicategory_covInfinityCat

open presheaves SiteSheaves

/-- **The values of `π_*` through the counit.** For a presheaf `G` on `C⁺` and a vertex `y` of
`Cov(C)`, components of `(π_* G)(y)` correspond to homotopy classes of maps `π^* j(y) ⟶ G`: a
component `q` goes to `ε_G ∘ π^*(q̂)`, where `q̂ : j(y) ⟶ π_* G` is its Yoneda class
(`yonedaClassEquiv`) and `ε` is the counit of `π^* ⊣ π_*` used by `α`. -/
@[expose] def projectionValueEquiv (G : (presheaves (plusSite J)) _⦋0⦌) (y : (covInfinityCat J) _⦋0⦌) :
    π₀ (kanValue ((projectionRightExtension J).app (op ⦋0⦌) G) y).obj ≃
      (HomotopyCategory.mk (X := presheaves (plusSite J))
          ((projectionRestriction J).app (op ⦋0⦌) (printedYonedaVertex y)) ⟶
        HomotopyCategory.mk G) :=
  (yonedaClassEquiv y _).symm.trans
    (Equiv.ofBijective _ (bijective_projectionCounit J (printedYonedaVertex y) G))

theorem projectionValueEquiv_apply (G : (presheaves (plusSite J)) _⦋0⦌)
    (y : (covInfinityCat J) _⦋0⦌)
    (q : π₀ (kanValue ((projectionRightExtension J).app (op ⦋0⦌) G) y).obj) :
    projectionValueEquiv J G y q = (mapHomotopyCategory (projectionRestriction J)).map
      ((yonedaClassEquiv y _).symm q) ≫ ho (projectionCounitEdge J G) :=
  rfl

/-- `projectionValueEquiv` is natural in the presheaf on `C⁺`. -/
theorem projectionValueEquiv_naturality {G' G : (presheaves (plusSite J)) _⦋0⦌} (p : Edge G' G)
    (y : (covInfinityCat J) _⦋0⦌)
    (q : π₀ (kanValue ((projectionRightExtension J).app (op ⦋0⦌) G') y).obj) :
    projectionValueEquiv J G y (mapπ₀ (kanValueMap (p.map (projectionRightExtension J)) y).hom q) =
      projectionValueEquiv J G' y q ≫ ho p := by
  have hq : (yonedaClassEquiv y _).symm
      (mapπ₀ (kanValueMap (p.map (projectionRightExtension J)) y).hom q) =
      (yonedaClassEquiv y _).symm q ≫ ho (p.map (projectionRightExtension J)) := by
    refine (Equiv.symm_apply_eq _).2 ?_
    rw [yonedaClassEquiv_apply, yonedaClass_comp]
    exact congrArg _ ((yonedaClassEquiv y _).apply_symm_apply q).symm
  rw [projectionValueEquiv_apply, projectionValueEquiv_apply, hq]
  exact map_comp_comp_eq _ _ _ _ _ _
    ((congrArg (· ≫ _) (mapHomotopyCategory_map_homMk _ _)).trans
      (projectionCounit_naturality J p))

/-- `projectionValueEquiv` is natural in the vertex of `Cov(C)`: restriction along an edge `w`
corresponds to precomposition with `π^* j(w)`. -/
theorem projectionValueEquiv_kanRestriction (G : (presheaves (plusSite J)) _⦋0⦌)
    {y' y : (covInfinityCat J) _⦋0⦌} (w : Edge y' y)
    (q : π₀ (kanValue ((projectionRightExtension J).app (op ⦋0⦌) G) y).obj) :
    projectionValueEquiv J G y'
        (mapπ₀ (kanRestriction ((projectionRightExtension J).app (op ⦋0⦌) G) w).hom q) =
      ho ((yonedaEdge w).map (projectionRestriction J)) ≫ projectionValueEquiv J G y q := by
  have hq : (yonedaClassEquiv y' _).symm
      (mapπ₀ (kanRestriction ((projectionRightExtension J).app (op ⦋0⦌) G) w).hom q) =
      ho (yonedaEdge w) ≫ (yonedaClassEquiv y _).symm q := by
    refine (Equiv.symm_apply_eq _).2 ?_
    rw [yonedaClassEquiv_apply, yonedaClass_yonedaEdge_comp]
    exact congrArg _ ((yonedaClassEquiv y _).apply_symm_apply q).symm
  rw [projectionValueEquiv_apply, projectionValueEquiv_apply, hq]
  exact map_comp_comp_eq' _ _ _ _ _ (mapHomotopyCategory_map_homMk _ _)

/-! ### The comparison `α` through the counit -/

/-- The identity-arrow vertex `s⁺(c) = (id_c, s(c))` of `C⁺`. -/
abbrev identityPlusVertex (c : C _⦋0⦌) : (plusSite J) _⦋0⦌ :=
  (identityArrowSection J).app (op ⦋0⦌) c

theorem projection_identityPlusVertex (c : C _⦋0⦌) :
    (projection J).app (op ⦋0⦌) (identityPlusVertex J c) =
      (maximalCoverSection J).app (op ⦋0⦌) c :=
  congrArg (fun f : C ⟶ covInfinityCat J ↦ f.app (op ⦋0⦌) c) (identityArrowSection_projection J)

theorem source_identityPlusVertex (c : C _⦋0⦌) :
    (source J).app (op ⦋0⦌) (identityPlusVertex J c) = c :=
  congrArg (fun f : C ⟶ C ↦ f.app (op ⦋0⦌) c) (identityArrowSection_source J)

/-- Components of a presheaf `X` on `Cov(C)` at `s(c)` are components of `π^* X` at `s⁺(c)`. -/
def identityPlusCast (c : C _⦋0⦌) (X : (presheaves (covInfinityCat J)) _⦋0⦌) :
    π₀ (kanValue X ((maximalCoverSection J).app (op ⦋0⦌) c)).obj →
      π₀ (kanValue ((projectionRestriction J).app (op ⦋0⦌) X) (identityPlusVertex J c)).obj :=
  cast (congrArg (fun K : KanCat.{u} ↦ π₀ K.obj)
    ((kanValue_restrict (projection J) X (identityPlusVertex J c)).trans
      (congrArg (kanValue X) (projection_identityPlusVertex J c)))).symm

/-- Components of a presheaf `F` on `C` at `c` are components of `e^* F` at `s⁺(c)`. -/
def identitySourceCast (c : C _⦋0⦌) (F : (presheaves C) _⦋0⦌) :
    π₀ (kanValue F c).obj →
      π₀ (kanValue ((sourceRestriction J).app (op ⦋0⦌) F) (identityPlusVertex J c)).obj :=
  cast (congrArg (fun K : KanCat.{u} ↦ π₀ K.obj)
    ((kanValue_restrict (source J) F (identityPlusVertex J c)).trans
      (congrArg (kanValue F) (source_identityPlusVertex J c)))).symm

/-- The map `κ_c : j(s⁺(c)) ⟶ π^* j(s(c))` classifying the identity of `s(c)`, viewed in
`(π^* j(s(c)))(s⁺(c)) = j(s(c))(s(c))`. -/
def identityPlusYoneda (c : C _⦋0⦌) :
    HomotopyCategory.mk (X := presheaves (plusSite J))
        (printedYonedaVertex (identityPlusVertex J c)) ⟶
      HomotopyCategory.mk ((projectionRestriction J).app (op ⦋0⦌)
        (printedYonedaVertex ((maximalCoverSection J).app (op ⦋0⦌) c))) :=
  let : (plusSite J).Quasicategory := plusSite_quasicategory J
  (yonedaClassEquiv _ _).symm (identityPlusCast J c _ (yonedaPoint _))

omit [C.Quasicategory] in
private theorem mapπ₀_kanValueMap_restrict_cast {A B : SSet.{u}} (f : A ⟶ B)
    {X' X : (presheaves B) _⦋0⦌} (p : Edge X' X) (a : A _⦋0⦌) {b : B _⦋0⦌}
    (hb : f.app (op ⦋0⦌) a = b) (y : π₀ (kanValue X' b).obj) :
    mapπ₀ (kanValueMap (p.map (restrict f)) a).hom
        (cast (congrArg (fun K : KanCat.{u} ↦ π₀ K.obj)
          ((kanValue_restrict f X' a).trans (congrArg (kanValue X') hb))).symm y) =
      cast (congrArg (fun K : KanCat.{u} ↦ π₀ K.obj)
          ((kanValue_restrict f X a).trans (congrArg (kanValue X) hb))).symm
        (mapπ₀ (kanValueMap p b).hom y) := by
  have h := mapπ₀_kanValueMap_restrict' f p a hb
    (cast (congrArg (fun K : KanCat.{u} ↦ π₀ K.obj)
      ((kanValue_restrict f X' a).trans (congrArg (kanValue X') hb))).symm y)
  rw [cast_cast, cast_eq] at h
  rw [← h, cast_cast, cast_eq]

/-- **The value of `Φ` at the maximal cover, evaluated at `s⁺(c)`.** For `a ∈ π₀ (π_* G)(s(c))`,
the class of `κ_c ≫ Φ_G(a) : j(s⁺(c)) ⟶ G` is the image of `a` under the counit
`ε_G : (π^* π_* G)(s⁺(c)) ⟶ G(s⁺(c))`. -/
theorem yonedaClass_identityPlusYoneda_comp (c : C _⦋0⦌) (G : (presheaves (plusSite J)) _⦋0⦌)
    (a : π₀ (kanValue ((projectionRightExtension J).app (op ⦋0⦌) G)
      ((maximalCoverSection J).app (op ⦋0⦌) c)).obj) :
    yonedaClass (identityPlusYoneda J c ≫ projectionValueEquiv J G _ a) =
      mapπ₀ (kanValueMap (projectionCounitEdge J G) (identityPlusVertex J c)).hom
        (identityPlusCast J c _ a) := by
  let : (plusSite J).Quasicategory := plusSite_quasicategory J
  obtain ⟨b, hb⟩ := exists_edge_of_homotopyCategory_hom ((yonedaClassEquiv _ _).symm a)
  have ha : a = mapπ₀ (kanValueMap b _).hom (yonedaPoint _) :=
    (((yonedaClassEquiv _ _).apply_symm_apply a).symm.trans (congrArg yonedaClass hb.symm)).trans
      (yonedaClass_homMk b)
  have hκ : yonedaClass (identityPlusYoneda J c) = identityPlusCast J c _ (yonedaPoint _) :=
    (yonedaClassEquiv _ _).apply_symm_apply _
  have hm : (mapHomotopyCategory (projectionRestriction J)).map ((yonedaClassEquiv _ _).symm a) =
      ho (b.map (projectionRestriction J)) :=
    (congrArg _ hb.symm).trans (mapHomotopyCategory_map_homMk _ _)
  refine (congrArg yonedaClass (assoc_congr _ _ _ _ hm)).trans ?_
  refine (yonedaClass_comp _ _).trans (congrArg _ ((yonedaClass_comp _ _).trans ?_))
  refine (congrArg _ hκ).trans ?_
  refine (mapπ₀_kanValueMap_restrict_cast (projection J) b _ (projection_identityPlusVertex J c)
    _).trans ?_
  exact congrArg _ ha.symm

/-- **The comparison `α` is the counit at `s⁺(c)`.** For a presheaf `F` on `C` and
`a ∈ π₀ H(F)(s(c))` with `H = π_* e^*`, the image of `a` under the counit `ε_{e^* F}` at `s⁺(c)` is
`α_F(a) ∈ π₀ F(c) = π₀ (e^* F)(s⁺(c))`. -/
theorem mapπ₀_projectionCounit_identityPlusVertex (c : C _⦋0⦌) (F : (presheaves C) _⦋0⦌)
    (a : π₀ (kanValue ((sourceRestriction J ≫ projectionRightExtension J).app (op ⦋0⦌) F)
      ((maximalCoverSection J).app (op ⦋0⦌) c)).obj) :
    mapπ₀ (kanValueMap (projectionCounitEdge J ((sourceRestriction J).app (op ⦋0⦌) F))
        (identityPlusVertex J c)).hom (identityPlusCast J c _ a) =
      identitySourceCast J c F (mapπ₀ (kanValueMap (comparisonEdge J F) c).hom
        (cast (congrArg (fun K : KanCat.{u} ↦ π₀ K.obj) (kanValue_restrict (maximalCoverSection J)
          ((sourceRestriction J ≫ projectionRightExtension J).app (op ⦋0⦌) F) c).symm) a)) := by
  have hv := (value_restrict (maximalCoverSection J)
    ((sourceRestriction J ≫ projectionRightExtension J).app (op ⦋0⦌) F) c).trans
    ((value_restrict (projection J)
      ((sourceRestriction J ≫ projectionRightExtension J).app (op ⦋0⦌) F)
        (identityPlusVertex J c)).trans (by rw [projection_identityPlusVertex])).symm
  have hw := ((value_restrict (source J) F (identityPlusVertex J c)).trans
    (by rw [source_identityPlusVertex])).symm
  have h := mapπ₀_kanValueMap_transport (comparisonEdge J F) c
    (projectionCounitEdge J ((sourceRestriction J).app (op ⦋0⦌) F)) (identityPlusVertex J c) hv hw
    (maximalCoverComparison_evaluation J F c)
    (cast (congrArg (fun K : KanCat.{u} ↦ π₀ K.obj) (kanValue_restrict (maximalCoverSection J)
      ((sourceRestriction J ≫ projectionRightExtension J).app (op ⦋0⦌) F) c).symm) a)
  unfold identityPlusCast identitySourceCast
  exact (congrArg _ (cast_cast _ _ a).symm).trans h.symm

/-! ### The local lifting of the canonical point, without `π_*` -/

/-- **`PointLiftsAlong` from a factorization in `P(C⁺)`.** Let `e : U ⟶ j(c)` and let `T` be a
covering sieve on `c`, with edge `ε : (c, T) ⟶ s(c)`. Suppose that every map
`μ : π^* j(s(c)) ⟶ e^* j(c)` which sends the identity of `s(c)` (through `κ_c`) to the identity of
`c` has the property that `μ ∘ π^* j(ε)` factors through `e^*(e) : e^* U ⟶ e^* j(c)` in the
homotopy category of `P(C⁺)`. Then `PointLiftsAlong J c e` holds. The hypothesis mentions neither
`π_*` nor the comparison `α`: these are eliminated by `projectionValueEquiv`. -/
theorem pointLiftsAlong_of_factorization {c : C _⦋0⦌} {U : (presheaves C) _⦋0⦌}
    (e : Edge U (printedYonedaVertex c))
    (T : CovCat.Fiber (infinityGrothendieckTopologyEquivHomotopy C J) (HomotopyCategory.mk c))
    (h : ∀ μ : HomotopyCategory.mk (X := presheaves (plusSite J))
        ((projectionRestriction J).app (op ⦋0⦌)
          (printedYonedaVertex ((maximalCoverSection J).app (op ⦋0⦌) c))) ⟶
        HomotopyCategory.mk ((sourceRestriction J).app (op ⦋0⦌) (printedYonedaVertex c)),
      yonedaClass (identityPlusYoneda J c ≫ μ) =
          identitySourceCast J c (printedYonedaVertex c) (yonedaPoint c) →
        ∃ ψ : HomotopyCategory.mk (X := presheaves (plusSite J))
            ((projectionRestriction J).app (op ⦋0⦌) (printedYonedaVertex (coverVertex J c T))) ⟶
            HomotopyCategory.mk ((sourceRestriction J).app (op ⦋0⦌) U),
          ψ ≫ ho (e.map (sourceRestriction J)) =
            ho ((yonedaEdge (coverEdge J c T)).map (projectionRestriction J)) ≫ μ) :
    PointLiftsAlong J c e := by
  intro a ha
  obtain ⟨ψ, hψ⟩ := h (projectionValueEquiv J _ _ a)
    (((yonedaClass_identityPlusYoneda_comp J c _ a).trans
      (mapπ₀_projectionCounit_identityPlusVertex J c _ a)).trans (congrArg _ ha))
  refine ⟨T, (projectionValueEquiv J _ _).symm ψ, (projectionValueEquiv J _ _).injective ?_⟩
  refine ((projectionValueEquiv_naturality J (e.map (sourceRestriction J)) _ _).trans ?_).trans
    (projectionValueEquiv_kanRestriction J _ (coverEdge J c T) a).symm
  exact (congrArg (· ≫ _) ((projectionValueEquiv J _ _).apply_symm_apply ψ)).trans hψ

/-- **HTT Remark 6.2.2.15, reduced to a factorization in `P(C⁺)`.** If for every covering sieve
`R` on `c` there is a covering sieve `T` on `c` satisfying the hypothesis of
`pointLiftsAlong_of_factorization` for the covering monomorphism `i : U_R ⟶ j(c)`, then the plus
unit `u_{j(c)}` factors through `i†`. -/
theorem plusUnitFactors_of_factorization
    (h : ∀ (c : C _⦋0⦌) (R : ObjectSieve c), R ∈ J.sieves c →
      ∃ T : CovCat.Fiber (infinityGrothendieckTopologyEquivHomotopy C J) (HomotopyCategory.mk c),
        ∀ μ : HomotopyCategory.mk (X := presheaves (plusSite J))
            ((projectionRestriction J).app (op ⦋0⦌)
              (printedYonedaVertex ((maximalCoverSection J).app (op ⦋0⦌) c))) ⟶
            HomotopyCategory.mk ((sourceRestriction J).app (op ⦋0⦌) (printedYonedaVertex c)),
          yonedaClass (identityPlusYoneda J c ≫ μ) =
              identitySourceCast J c (printedYonedaVertex c) (yonedaPoint c) →
            ∃ ψ : HomotopyCategory.mk (X := presheaves (plusSite J))
                ((projectionRestriction J).app (op ⦋0⦌)
                  (printedYonedaVertex (coverVertex J c T))) ⟶
                HomotopyCategory.mk ((sourceRestriction J).app (op ⦋0⦌)
                  (edgeSource (monoOfSieve R))),
              ψ ≫ ho (((coveringEdge (monoOfSieve R)).ofEq rfl (monoOfSieve_target R)).map
                  (sourceRestriction J)) =
                ho ((yonedaEdge (coverEdge J c T)).map (projectionRestriction J)) ≫ μ) :
    PlusUnitFactors J :=
  plusUnitFactors_of_coverPointLifts J fun c R hR ↦
    let ⟨T, hT⟩ := h c R hR
    pointLiftsAlong_of_factorization J _ T hT

end CoveringSievePlus

end

end HigherToposTheory
