module

public import HigherToposTheory.Chapter7.WielandFiniteOrbitCover
public import HigherToposTheory.Chapter7.WielandFiniteSiteSheaves
public import HigherToposTheory.Chapter6.SheavesOnDisjointFamilies
public import HigherToposTheory.Chapter6.PresheafConnectivity
import all HigherToposTheory.Chapter6.PresheafConnectivity
import all HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter6.ProductDiagramLegs
public import HigherToposTheory.Chapter1.OppositeEdgeHomotopies
import all HigherToposTheory.Chapter6.TopologicalLocalizations.PresheafLocalization
import all HigherToposTheory.Chapter2.OppositeColimitDiagrams
import all LeanFormalizations.Quasicategories.OvercategoryOpposite
import all HigherToposTheory.Chapter4.CoproductColimits
import all HigherToposTheory.Chapter4.PushoutPasting
import HigherToposTheory.Chapter5.DiagramsIntoTruncated
import all HigherToposTheory.Chapter5.GeneratedLocalSmallness
import HigherToposTheory.Chapter6.CanonicalSheafProducts
import HigherToposTheory.Chapter6.ElementaryToposCartesianClosed
import HigherToposTheory.Chapter6.ConnectivityUniverseLift
import all HigherToposTheory.Chapter7.CoherentNerveMonomorphisms
import all HigherToposTheory.Chapter7.WielandNativeCoverComparison
import all HigherToposTheory.Chapter6.OrdinaryPrintedYonedaDensity

/-! The finite-action orbit cover as a cone of the lifted nerve. Its specified
legs are the original monic inclusions used in the disjoint sheaf product test
for HTT Warning 7.2.2.31. -/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint simplicialJoinOpIso simplicialJoinOpIso_naturality
  oppositeUnderJoinSimplexIso yonedaEquiv_map_op)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.WielandProfiniteSite

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable (p : ℕ) [Fact p.Prime]

/-- Universe-correct discrete index for the family in the space-valued
presheaf category. -/
abbrev liftedFiniteOrbitIndex (X : FiniteSite p) := ULift.{1} (finiteOrbitIndex p X)

private abbrev Site := nerve (FiniteSite p)
private abbrev U := SSet.uliftFunctor.{1,0}

/-- The lifted site edge attached to an orbit class is obtained from the
actual inclusion, with no choice of a representative of its homotopy class. -/
abbrev finiteOrbitEdge (X : FiniteSite p) (a : liftedFiniteOrbitIndex p X) :=
  nerve.edgeMk (finiteOrbitι p X a.down)

/-- The right cone with apex the finite action and legs its original orbit inclusions. -/
def finiteOrbitCone (X : FiniteSite p) :
    simplicialJoin (nerve (Discrete (liftedFiniteOrbitIndex p X))) (Δ[0] : SSet.{1}) ⟶
      SSet.uliftFunctor.{1,0}.obj (nerve (FiniteSite p)) :=
  edgeFamilyCone fun a ↦ SiteSheaves.uliftEdge (finiteOrbitEdge p X a)

theorem finiteOrbitCone_apex (X : FiniteSite p) :
    SSet.yonedaEquiv (simplicialJoinInr _ _ ≫ finiteOrbitCone p X) = ULift.up (nerveEquiv.symm X) :=
  yonedaEquiv_simplicialJoinInr_comp_edgeFamilyCone _

theorem finiteOrbitCone_leg (X : FiniteSite p) (a : liftedFiniteOrbitIndex p X) :
    (joinConeLeg (finiteOrbitCone p X) (SSet.yonedaEquiv (discreteNerveVertex _ a))).edge =
      (SiteSheaves.uliftEdge (finiteOrbitEdge p X a)).edge :=
  joinConeLeg_edgeFamilyCone_edge _ _

private instance : (U.obj (Site p)).Quasicategory :=
  (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2 inferInstance

/-- A pullback square is a strongly cartesian lift for the codomain fibration. -/
private theorem isFibered_codomain (I : Type) [SmallCategory I] [HasPullbacks I] :
    (Arrow.rightFunc : Arrow I ⥤ I).IsFibered := by
  refine Functor.IsFibered.of_exists_isStronglyCartesian fun a R f ↦ ?_
  let b : Arrow I := Arrow.mk (pullback.snd a.hom f)
  let φ : b ⟶ a := Arrow.homMk (pullback.fst a.hom f) f pullback.condition
  refine ⟨b, φ, { toIsHomLift := IsHomLift.map _ φ, universal_property' := ?_ }⟩
  intro c g τ hτ
  have ht : g ≫ f = τ.right := IsHomLift.eq_of_isHomLift Arrow.rightFunc _ τ
  let χ : c ⟶ b := Arrow.homMk
    (pullback.lift τ.left (c.hom ≫ g) (by rw [Category.assoc, ht, τ.w])) g
    (by simp [b])
  refine ⟨χ, ⟨IsHomLift.map _ χ, ?_⟩, ?_⟩
  · apply Arrow.hom_ext
    · exact pullback.lift_fst _ _ _
    · exact ht
  · rintro ψ ⟨hg, hψ⟩
    have hr : g = ψ.right := IsHomLift.eq_of_isHomLift Arrow.rightFunc _ ψ
    apply Arrow.hom_ext
    · apply pullback.hom_ext
      · exact (congrArg Arrow.Hom.left hψ).trans (pullback.lift_fst _ _ _).symm
      · simp [χ, b, hr]
    · exact hr.symm

private theorem orbitSite_target :
    IsCartesianFibration (arrowEndpoint (U.obj (Site p)) 1) := by
  let _ := isFibered_codomain (FiniteSite p)
  exact SiteSheaves.isCartesianFibration_arrowEndpoint_lift
    (ElementaryToposCartesianClosed.isCartesianFibration_arrowTarget_nerve_of_isFibered _)

private theorem orbitLeg_mono (X : FiniteSite p) (a : liftedFiniteOrbitIndex p X) :
    IsMonomorphism (SiteSheaves.uliftEdge (finiteOrbitEdge p X a)) :=
  (IndAmbient.isTruncatedMorphism_liftEdge_iff.{0,1} (-1) (finiteOrbitEdge p X a)).2
    (isMonomorphism_edgeMk _)

private abbrev E := nerveCounitEquivalence (FiniteSite p)
private abbrev N := OrdinaryPresheafDensity.ordinaryNerveHomotopyFunctor (J := FiniteSite p)

private theorem covering_iff {d : (Site p) _⦋0⦌} (S : Sieve (HomotopyCategory.mk d)) :
    sieveEquivObjectSieve d S ∈ (finiteInfinityTopology p).sieves d ↔
      Sieve.functorPullback (E p).inverse (S.pullback ((E p).unitInv.app _)) ∈
        finiteTopology p ((E p).functor.obj (.mk d)) := by
  change S ∈ (infinityGrothendieckTopologyEquivHomotopy _ (finiteInfinityTopology p)) _ ↔ _
  unfold finiteInfinityTopology infinityGrothendieckTopologyNerveEquiv
  change S ∈ (infinityGrothendieckTopologyEquivHomotopy _
    ((infinityGrothendieckTopologyEquivHomotopy _).symm
      ((grothendieckTopologyEquivOfEquivalence (E p)).symm (finiteTopology p)))) _ ↔ _
  rw [Equiv.apply_symm_apply]
  rfl

private theorem cover_mapped (X : FiniteSite p) (F : FiniteSite p ⥤ FiniteSite p) (h : F = 𝟭 _)
    (S : Sieve (F.obj X)) (hS : ∀ a, S (F.map (finiteOrbitι p X a))) :
    S ∈ finiteTopology p (F.obj X) := by
  subst F
  apply (finiteTopology p).superset_covering _ (finiteOrbitι_cover p X)
  exact (Sieve.generate_le_iff _ _).mpr (Presieve.ofArrows_le_iff.mpr hS)

private theorem orbit_covering (X : FiniteSite p) (S : Sieve (HomotopyCategory.mk (X := Site p) (nerveEquiv.symm X)))
    (hS : ∀ a, S (homMk (finiteOrbitEdge p X a))) :
    sieveEquivObjectSieve (C := Site p) (nerveEquiv.symm X) S ∈ (finiteInfinityTopology p).sieves (nerveEquiv.symm X) := by
  apply (covering_iff p S).2
  apply cover_mapped p X (N p ⋙ (E p).functor) nerveCounitEquivalence_functor_comp
  intro a
  let f := (N p).map (finiteOrbitι p X a)
  change S (((E p).functor ⋙ (E p).inverse).map f ≫ (E p).unitInv.app _)
  rw [(E p).unitInv.naturality]
  exact S.downward_closed (hS ⟨a⟩) _

private theorem disjoint_mapped {X D : FiniteSite p} {a b : finiteOrbitIndex p X} (hab : a ≠ b)
    (F : FiniteSite p ⥤ FiniteSite p) (h : F = 𝟭 _)
    (u : D ⟶ F.obj ((orbitInclusion p).obj ⟨finiteOrbitLevel p X a⟩))
    (v : D ⟶ F.obj ((orbitInclusion p).obj ⟨finiteOrbitLevel p X b⟩))
    (w : u ≫ F.map (finiteOrbitι p X a) = v ≫ F.map (finiteOrbitι p X b)) :
    (⊥ : Sieve D) ∈ finiteTopology p D := by
  subst F
  exact empty_cover_of_distinct_finiteOrbitι p hab u v w

private theorem orbit_disjoint (X : FiniteSite p) (a b : liftedFiniteOrbitIndex p X)
    (hab : a ≠ b) (d : (Site p) _⦋0⦌) (u : (Site p).Edge d _)
    (v : (Site p).Edge d _)
    (w : homMk u ≫ homMk (finiteOrbitEdge p X a) = homMk v ≫ homMk (finiteOrbitEdge p X b)) :
    (⊥ : ObjectSieve d) ∈ (finiteInfinityTopology p).sieves d := by
  let S := (sieveEquivObjectSieve d).symm ⊥
  have h : (⊥ : Sieve ((E p).functor.obj (.mk d))) ∈ finiteTopology p _ :=
    disjoint_mapped p (fun e ↦ hab (ULift.ext e)) (N p ⋙ (E p).functor)
      nerveCounitEquivalence_functor_comp ((E p).functor.map (homMk u)) ((E p).functor.map (homMk v))
      (by simpa only [Functor.comp_map, Functor.map_comp, N, OrdinaryPresheafDensity.ordinaryNerveHomotopyFunctor, finiteOrbitEdge] using congrArg (E p).functor.map w)
  simpa only [S, OrderIso.apply_symm_apply] using
    (covering_iff p S).2 ((finiteTopology p).superset_covering bot_le h)

/-- On an arbitrary finite continuous action the sheaf value is the space-valued product
of the values on its transitive components. Its projections are induced by the actual
inclusions recorded in `finiteOrbitCone_leg`. The family may be empty. -/
theorem isLimitDiagram_finiteOrbitProduct (X : FiniteSite p) (G : (finiteInfinitySheaves p) _⦋0⦌) :
    IsLimitDiagram (liftedOppositeCone (finiteOrbitCone p X) ≫
      (functionSpaceVertexEquiv _ _).symm G.val) := by
  apply SiteSheaves.isLimitDiagram_of_disjoint_covering (J := finiteInfinityTopology p)
    (orbitSite_target p) (finiteOrbitEdge p X) _ (finiteOrbitCone_apex p X) (finiteOrbitCone_leg p X)
    (orbit_covering p X) (orbit_disjoint p X) (orbitLeg_mono p X)
  rw [Equiv.apply_symm_apply]
  exact (SiteSheaves.mem_sheavesOnSite_iff _ _).1 G.property

/-- The product cone with its base indexed by the discrete category of orbit classes. -/
def finiteOrbitValueCone (X : FiniteSite p) (G : (finiteInfinitySheaves p) _⦋0⦌) :
    simplicialLeftCone (nerve (Discrete (liftedFiniteOrbitIndex p X))) ⟶ spaces.{0} :=
  SiteSheaves.familyValueCone (finiteOrbitEdge p X) ((functionSpaceVertexEquiv _ _).symm G.val)

private abbrev PresheafIndex := SSet.uliftFunctor.{1,0}.obj (Site p).op

/-- The orbit cone in the opposite site, indexed by the discrete nerve itself. -/
private def productIndexCone (X : FiniteSite p) :
    simplicialLeftCone (nerve (Discrete (liftedFiniteOrbitIndex p X))) ⟶ PresheafIndex p :=
  simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{1}) ×ₘ (discreteNerveOpIso _).inv) ≫
    liftedOppositeCone (finiteOrbitCone p X)

private theorem productIndexCone_limiting (X : FiniteSite p) (G : (finiteInfinitySheaves p) _⦋0⦌) :
    IsProductDiagram (productIndexCone p X ≫ (functionSpaceVertexEquiv _ _).symm G.val) :=
  by
    unfold productIndexCone IsProductDiagram
    rw [Category.assoc]
    exact (isLimitDiagram_iff_of_iso (discreteNerveOpIso (liftedFiniteOrbitIndex p X)).symm _).1
      (isLimitDiagram_finiteOrbitProduct p X G)

universe u
private theorem opp_leg {K C : SSet.{u}} (q : simplicialRightCone K ⟶ C) (k : K _⦋0⦌) :
    (limitConeLeg (oppositeCoconeDiagram q) (opObjEquiv.symm k)).edge =
      opObjEquiv.symm (joinConeLeg q k).edge := by
  let I := (Δ[0] : SSet.{u})
  let j := (SSet.const k : I ⟶ K)
  have v : SSet.const (opObjEquiv.symm k) = (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map j := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const, yonedaEquiv_map_op, SSet.yonedaEquiv_const]
  have n :
      simplicialJoinBifunctor.map (𝟙 I.op ×ₘ opFunctor.map j) ≫ (simplicialJoinOpIso K I).inv =
        (simplicialJoinOpIso I I).inv ≫ opFunctor.map (simplicialJoinBifunctor.map (j ×ₘ 𝟙 I)) := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
    rw [← opFunctor.map_id I]
    exact (simplicialJoinOpIso_naturality j (𝟙 I)).symm
  rw [limitConeLeg_edge, joinConeLeg_edge, ← yonedaEquiv_map_op]
  apply congrArg SSet.yonedaEquiv
  unfold oppositeCoconeDiagram joinConeLegMap
  simp only [oppositeUnderJoinSimplexIso, Iso.trans_inv, Functor.mapIso_inv, Iso.prod_inv,
    Iso.refl_inv, Functor.map_comp, Category.assoc]
  change (simplicialJoinStdIso 0 0).inv ≫ simplicialJoinBifunctor.map (𝟙 I ×ₘ (SSet.const (opObjEquiv.symm k) : I ⟶ K.op)) ≫
    simplicialJoinBifunctor.map ((stdSimplex.opIso ⦋0⦌).inv ×ₘ 𝟙 K.op) ≫ (simplicialJoinOpIso K I).inv ≫ opFunctor.map q = _
  rw [v]
  have aux : (𝟙 I ×ₘ ((stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map j)) ≫
      ((stdSimplex.opIso ⦋0⦌).inv ×ₘ 𝟙 K.op) =
      ((stdSimplex.opIso ⦋0⦌).inv ×ₘ (stdSimplex.opIso ⦋0⦌).inv) ≫
        (𝟙 I.op ×ₘ opFunctor.map j) := by
    apply Prod.ext
    · exact (Category.id_comp _).trans (Category.comp_id _).symm
    · exact Category.comp_id _
  rw [← Functor.map_comp_assoc, aux, Functor.map_comp_assoc, reassoc_of% n]
  have v' := congrArg ((simplicialJoinStdIso 0 0).inv ≫ ·) simplicialJoinStdIso_zero_zero_op.{u}
  simp only [Iso.inv_hom_id_assoc] at v'
  have eq := congrArg (· ≫ opFunctor.map (simplicialJoinBifunctor.map (j ×ₘ 𝟙 I)) ≫ opFunctor.map q) v'.symm
  simpa only [Category.assoc] using eq

private theorem reindex_leg {K L C : SSet.{u}} (g : K ⟶ L) (q : simplicialLeftCone L ⟶ C)
    (k : K _⦋0⦌) :
    (limitConeLeg (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ g) ≫ q) k).edge =
      (limitConeLeg q (g.app (op ⦋0⦌) k)).edge := by
  rw [limitConeLeg_edge, limitConeLeg_edge, ← Functor.map_comp_assoc]
  congr 3
  apply congrArg simplicialJoinBifunctor.map
  apply Prod.ext
  · exact Category.id_comp _
  · exact SSet.const_comp _ _

private theorem postcomp_leg {K C D : SSet.{u}} (q : simplicialLeftCone K ⟶ C) (F : C ⟶ D)
    (k : K _⦋0⦌) : (limitConeLeg (q ≫ F) k).edge = F.app (op ⦋1⦌) (limitConeLeg q k).edge := by
  rw [limitConeLeg_edge, limitConeLeg_edge, ← SSet.yonedaEquiv_comp]
  simp only [Category.assoc]

/-- The projection on each orbit factor is the restriction along the original orbit inclusion,
as an equality of simplicial edges of spaces. -/
theorem finiteOrbitValueCone_projection (X : FiniteSite p) (G : (finiteInfinitySheaves p) _⦋0⦌)
    (a : liftedFiniteOrbitIndex p X) :
    (limitConeLeg (finiteOrbitValueCone p X G) (discreteVertex a)).edge =
      ((SiteSheaves.uliftEdge (opEdge (finiteOrbitEdge p X a))).map
        ((functionSpaceVertexEquiv _ _).symm G.val)).edge := by
  let F := (functionSpaceVertexEquiv _ _).symm G.val
  change (limitConeLeg (productIndexCone p X ≫ F) (discreteVertex a)).edge = _
  rw [postcomp_leg, productIndexCone, reindex_leg, liftedOppositeCone, postcomp_leg]
  have h := (opp_leg (finiteOrbitCone p X) (SSet.yonedaEquiv (discreteNerveVertex _ a))).trans
    (congrArg opObjEquiv.symm (finiteOrbitCone_leg p X a))
  exact congrArg (fun z ↦ F.app (op ⦋1⦌) ((liftedOppositeIso (Site p)).inv.app _ z)) h

/-- The canonical orbit-value cone is an infinity-categorical product cone in spaces. -/
theorem isProductDiagram_finiteOrbitValueCone (X : FiniteSite p) (G : (finiteInfinitySheaves p) _⦋0⦌) :
    IsProductDiagram (finiteOrbitValueCone p X G) := productIndexCone_limiting p X G

private abbrev indexVertex (X : FiniteSite p) : (PresheafIndex p) _⦋0⦌ :=
  ULift.up (SSet.opObjEquiv.symm (nerveEquiv.symm X))

private theorem productIndexCone_apex (X : FiniteSite p) :
    limitConeApex (productIndexCone p X) = indexVertex p X := by
  unfold limitConeApex productIndexCone
  rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp]
  unfold liftedOppositeCone
  rw [← Category.assoc, SSet.yonedaEquiv_comp]
  have h := oppositeCoconeDiagram_apex (finiteOrbitCone p X)
  change SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ oppositeCoconeDiagram (finiteOrbitCone p X)) = _ at h
  rw [h]
  exact congrArg (fun z : (U.obj (Site p)) _⦋0⦌ ↦
    (liftedOppositeIso (Site p)).inv.app (op ⦋0⦌) (opObjEquiv.symm z)) (finiteOrbitCone_apex p X)

private theorem productIndexCone_value (X : FiniteSite p) (a : liftedFiniteOrbitIndex p X) :
    (simplicialJoinInr _ _ ≫ productIndexCone p X).app (op ⦋0⦌) (discreteVertex a) =
      indexVertex p ((orbitInclusion p).obj ⟨finiteOrbitLevel p X a.down⟩) := by
  -- The base of the opposite cone consists of the original orbit objects.
  unfold productIndexCone
  rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc]
  unfold liftedOppositeCone
  rw [← Category.assoc (simplicialJoinInr _ _), oppositeCoconeDiagram_restrict]
  change (liftedOppositeIso _).inv.app _ (opObjEquiv.symm
    ((simplicialJoinInl _ _ ≫ finiteOrbitCone p X).app _ (discreteVertex a))) = _
  have hv := edgeFamilyCone_app_discreteNerveVertex (fun i ↦ SiteSheaves.uliftEdge (finiteOrbitEdge p X i)) a
  rw [show (simplicialJoinInl _ _ ≫ finiteOrbitCone p X).app (op ⦋0⦌) (discreteVertex a) = _ from hv]
  rfl

/-! A natural map of products is invertible if its given component at every factor is invertible. -/

private theorem isIso_between_fans {D : Type*} [Category* D] {A : Type*}
    {x y : D} {s t : A → D} (π : ∀ a, x ⟶ s a) (ρ : ∀ a, y ⟶ t a)
    (hπ : IsLimit (Fan.mk x π)) (hρ : IsLimit (Fan.mk y ρ))
    (μ : x ⟶ y) (e : ∀ a, s a ⟶ t a) [∀ a, IsIso (e a)]
    (nat : ∀ a, π a ≫ e a = μ ≫ ρ a) : IsIso μ := by
  let ν := Fan.IsLimit.lift hπ fun a ↦ ρ a ≫ inv (e a)
  have hν (a : A) : ν ≫ π a = ρ a ≫ inv (e a) := Fan.IsLimit.fac hπ _ a
  refine ⟨⟨ν, Fan.IsLimit.hom_ext hπ _ _ (fun a ↦ ?_), Fan.IsLimit.hom_ext hρ _ _ (fun a ↦ ?_)⟩⟩
  · change (μ ≫ ν) ≫ π a = 𝟙 _ ≫ π a
    rw [Category.assoc, hν, ← Category.assoc, ← nat, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id, Category.id_comp]
  · change (ν ≫ μ) ≫ ρ a = 𝟙 _ ≫ ρ a
    rw [Category.assoc, ← nat, ← Category.assoc, hν, Category.assoc, IsIso.inv_hom_id,
      Category.comp_id, Category.id_comp]

private theorem isIsoAt_product {A : Type 1} {P : SSet.{1}}
    (q : simplicialLeftCone (nerve (Discrete A)) ⟶ P) {F G : P ⟶ spaces.{0}}
    (f : Edge (functionSpaceVertexEquiv _ _ F) (functionSpaceVertexEquiv _ _ G))
    (hF : IsProductDiagram (q ≫ F)) (hG : IsProductDiagram (q ≫ G))
    (h : ∀ a : A, IsIso (homMk (functionSpaceEdgeValue f
      ((simplicialJoinInr _ _ ≫ q).app (op ⦋0⦌) (discreteVertex a))))) :
    IsIso (homMk (functionSpaceEdgeValue f (limitConeApex q))) := by
  apply isIso_between_fans _ _ hF.nonempty_isLimit_fan.some hG.nonempty_isLimit_fan.some _
    (fun a ↦ homMk (functionSpaceEdgeValue f
      ((simplicialJoinInr _ _ ≫ q).app (op ⦋0⦌) (discreteVertex a))))
  intro a
  rw [homMk_limitConeLeg_comp, homMk_limitConeLeg_comp, mapHomotopyCategory_map_homMk,
    mapHomotopyCategory_map_homMk]
  exact functionSpaceEdgeValue_naturality f (limitConeLeg q (discreteVertex a))

/-- Evaluation of the underlying space-valued presheaf at the specified finite action. -/
def finiteSheafEvaluation (X : FiniteSite p) : finiteInfinitySheaves p ⟶ spaces.{0} :=
  (SiteSheaves.sheavesOnSite (finiteInfinityTopology p)).ι ≫
    presheaves.evaluation (C := nerve (FiniteSite p)) (nerveEquiv.symm X)

/-- The product space at the cone point is the value of the given sheaf at the original action. -/
theorem finiteOrbitValueCone_apex (X : FiniteSite p) (G : (finiteInfinitySheaves p) _⦋0⦌) :
    limitConeApex (finiteOrbitValueCone p X G) = (finiteSheafEvaluation p X).app (op ⦋0⦌) G := by
  let F := (functionSpaceVertexEquiv _ _).symm G.val
  change SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ productIndexCone p X ≫ F) = _
  rw [← Category.assoc, SSet.yonedaEquiv_comp]
  change F.app (op ⦋0⦌) (limitConeApex (productIndexCone p X)) = _
  rw [productIndexCone_apex]
  exact (presheaves.evaluation_vertex (nerveEquiv.symm X) G.val).symm

/-- The factor attached to an orbit class is evaluation on its standard orbit. -/
theorem finiteOrbitValueCone_factor (X : FiniteSite p) (G : (finiteInfinitySheaves p) _⦋0⦌)
    (a : liftedFiniteOrbitIndex p X) :
    (simplicialJoinInr _ _ ≫ finiteOrbitValueCone p X G).app (op ⦋0⦌) (discreteVertex a) =
      (finiteSheafEvaluation p ((orbitInclusion p).obj ⟨finiteOrbitLevel p X a.down⟩)).app (op ⦋0⦌) G := by
  let F := (functionSpaceVertexEquiv _ _).symm G.val
  change F.app (op ⦋0⦌) ((simplicialJoinInr _ _ ≫ productIndexCone p X).app _ (discreteVertex a)) = _
  rw [productIndexCone_value]
  exact (presheaves.evaluation_vertex _ G.val).symm

private theorem iso_of_same_simplex {C : SSet} {x y x' y' : C _⦋0⦌}
    (u : Edge x y) (v : Edge x' y') (h : u.edge = v.edge) : IsIso (homMk u) ↔ IsIso (homMk v) := by
  have hx := u.src_eq.symm.trans ((congrArg (C.δ 1) h).trans v.src_eq)
  have hy := u.tgt_eq.symm.trans ((congrArg (C.δ 0) h).trans v.tgt_eq)
  subst x' y'
  rw [Edge.ext h]

/-- A sheaf morphism invertible on the standard transitive actions is invertible on each
finite action. The induced arrow on the product is the evaluation of the given morphism. -/
theorem isIso_finiteSheafEvaluation_of_orbits {S T : (finiteInfinitySheaves p) _⦋0⦌}
    (f : Edge S T) (h : ∀ n : ℕ, IsIso (homMk (f.map (finiteSheafEvaluation p ((orbitInclusion p).obj ⟨n⟩)))))
    (X : FiniteSite p) : IsIso (homMk (f.map (finiteSheafEvaluation p X))) := by
  let F := (functionSpaceVertexEquiv _ _).symm S.val
  let G := (functionSpaceVertexEquiv _ _).symm T.val
  let e : Edge (functionSpaceVertexEquiv _ _ F) (functionSpaceVertexEquiv _ _ G) :=
    (f.map (SiteSheaves.sheavesOnSite (finiteInfinityTopology p)).ι).ofEq
      (Equiv.apply_symm_apply _ _).symm (Equiv.apply_symm_apply _ _).symm
  have ev (Y : FiniteSite p) :
      IsIso (homMk (functionSpaceEdgeValue e (indexVertex p Y))) ↔
        IsIso (homMk (f.map (finiteSheafEvaluation p Y))) :=
    iso_of_same_simplex _ _ rfl
  apply (ev X).1
  rw [← productIndexCone_apex p X]
  apply isIsoAt_product _ e (productIndexCone_limiting p X S) (productIndexCone_limiting p X T)
  intro a
  rw [productIndexCone_value]
  exact (ev _).2 (h _)

/-- Evaluation on the standard orbits detects equivalences in the actual finite-site
∞-category of sheaves of spaces. -/
theorem isIso_iff_forall_orbitEvaluation {S T : (finiteInfinitySheaves p) _⦋0⦌} (f : Edge S T) :
    IsIso (homMk f) ↔ ∀ n : ℕ, IsIso (homMk (f.map (finiteSheafEvaluation p ((orbitInclusion p).obj ⟨n⟩)))) := by
  refine ⟨fun hf n ↦ ?_, fun h ↦ ?_⟩
  · rw [← mapHomotopyCategory_map_homMk]
    infer_instance
  · let ι := (SiteSheaves.sheavesOnSite (finiteInfinityTopology p)).ι
    obtain ⟨ff⟩ : Nonempty (mapHomotopyCategory ι).FullyFaithful := (isFullyFaithful_fullSubcategory_ι (C := presheaves (Site p))
      (fun F ↦ LocalEquivalences.IsLocal (SiteSheaves.coveringSubobjectMaps (finiteInfinityTopology p))
        (HomotopyCategory.objEquiv F))).ordinary
    have hι : IsIso (homMk (f.map ι)) := by
      apply (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_homMk_iff _).2
      intro a
      let X : FiniteSite p := nerveEquiv (opObjEquiv a.down)
      have ha : indexVertex p X = a := by
        apply ULift.ext
        apply opObjEquiv.injective
        exact (Equiv.symm_apply_apply nerveEquiv _)
      rw [← ha]
      exact (iso_of_same_simplex _ _ rfl).1 (isIso_finiteSheafEvaluation_of_orbits p f h X)
    have : IsIso ((mapHomotopyCategory ι).map (homMk f)) := by
      rw [mapHomotopyCategory_map_homMk]
      exact hι
    exact ff.isIso_of_isIso_map (homMk f)

end
end HigherToposTheory.WielandProfiniteSite
