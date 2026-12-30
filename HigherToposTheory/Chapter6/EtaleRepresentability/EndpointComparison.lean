module

import all HigherToposTheory.Chapter5.AdjunctionUnitExchange
import all HigherToposTheory.Chapter6.AdjunctionCounits
import all HigherToposTheory.Chapter6.LTopUniversalSheafMorphisms
import all HigherToposTheory.Chapter6.UniversalToposSheafMorphisms
import all HigherToposTheory.Chapter5.AdjunctionUnitComparison
import all HigherToposTheory.Chapter6.ArrowSquares
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.ChartPasting
import all HigherToposTheory.Chapter6.EtaleRepresentabilityTransport
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.RepresentableUnitIsoCore
import all HigherToposTheory.Chapter1.SpacesComponents
import all HigherToposTheory.Chapter6.EtaleRepresentabilityAssembly
import all HigherToposTheory.Chapter6.GrothendieckTopologies
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.Fibers
import all HigherToposTheory.Chapter6.FunctorFamilies
import all HigherToposTheory.Chapter3.CartesianExponentials
import LeanFormalizations.Quasicategories.PointwiseIsomorphisms

section
open CategoryTheory SSet
open HigherToposTheory.SliceClassification
open scoped Simplicial

universe u

namespace HigherToposTheory.EtaleGroupoidResolution

/-- Transport a factorization of squares along a comparison homotopy. The
equality is in the homotopy category of arrows, before taking endpoints. -/
private theorem arrowTransport {C D E : SSet.{u}} (R : C ⟶ D) (L : D ⟶ E) (S : C ⟶ E)
    (H : SSet.Homotopy (R ≫ L) S)
    {ρ α : (Δ[1] : SSet.{u}) ⟶ C} {p : (Δ[1] : SSet.{u}) ⟶ D}
    (B : functorHomotopyObj ρ ⟶ functorHomotopyObj α)
    (c : functorHomotopyObj p ⟶ functorHomotopyObj (ρ ≫ R))
    (s : functorHomotopyObj p ⟶ functorHomotopyObj (α ≫ R))
    (h : c ≫ natTransWhiskerRight R rfl rfl B = s) :
    (natTransWhiskerRight L rfl rfl c ≫ natTransHom (homotopyPrecomp ρ H)) ≫
        natTransWhiskerRight S rfl rfl B =
      natTransWhiskerRight L rfl rfl s ≫ natTransHom (homotopyPrecomp α H) := by
  have naturality := natTransWhisker_exchange rfl rfl rfl rfl B (natTransHom H)
  rw [natTransWhiskerLeft_natTransHom ρ rfl rfl H (homotopyPrecomp ρ H) rfl,
    natTransWhiskerLeft_natTransHom α rfl rfl H (homotopyPrecomp α H) rfl,
    natTransWhiskerRight_comp_functor R L rfl rfl rfl rfl rfl rfl] at naturality
  rw [Category.assoc, ← naturality, ← Category.assoc,
    ← natTransWhiskerRight_comp L rfl rfl rfl, h]


open LargeUniverseToposSheaves LTopUniversalSheafMorphisms

variable {X Y : SSet.{u + 1}} (f : GeometricMorphism.{u, u + 1} Y X)

/-- Restriction of the comparison homotopy gives the specified square of
HTT 6.3.5.22, including its two-cell. -/
private theorem lTopArrowComparison_h
    (e : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})) :
    (homotopyPrecomp e (lTopBaseChangeComparisonHomotopy f)).h = inducedLTopSquare f e :=
  rfl

/-- HTT 6.3.5.25, p. 631. The same comparison B factors the transported
squares over Y, with the original commutativity path retained in ho(Arr). -/
private theorem lTopArrowTransport
    {ρ α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})}
    {p : (Δ[1] : SSet.{u + 2}) ⟶ (largeSheaves.{u} X : SSet.{u + 2})}
    (B : functorHomotopyObj ρ ⟶ functorHomotopyObj α)
    (c : functorHomotopyObj p ⟶ functorHomotopyObj (ρ ≫ lTopSheafRestriction f.targetTopos))
    (s : functorHomotopyObj p ⟶ functorHomotopyObj (α ≫ lTopSheafRestriction f.targetTopos))
    (h : c ≫ natTransWhiskerRight (lTopSheafRestriction f.targetTopos) rfl rfl B = s) :
    let L := (largeGeometricMorphism f).inverseImage
    let H := lTopBaseChangeComparisonHomotopy f
    (natTransWhiskerRight L rfl rfl c ≫ natTransHom (homotopyPrecomp ρ H)) ≫
        natTransWhiskerRight (lTopSheafRestriction f.sourceTopos) rfl rfl B =
      natTransWhiskerRight L rfl rfl s ≫ natTransHom (homotopyPrecomp α H) :=
  arrowTransport _ _ _ (lTopBaseChangeComparisonHomotopy f) B c s h


end HigherToposTheory.EtaleGroupoidResolution

end

section
open CategoryTheory MonoidalCategory SSet
open LeanFormalizations.Quasicategories (arrowEndpoint)
open HigherToposTheory.SliceClassification
open HigherToposTheory.LargeUniverseToposSheaves
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.UniversalToposSheafMorphisms
open HigherToposTheory.EtaleRepresentableUniversal (cartesianClass26)
open HigherToposTheory.EtaleRepresentabilityTransport (evalLargeSheaf isPullbackSquare_comp_evalLargeSheaf)
open scoped Simplicial

universe u

namespace HigherToposTheory.EtaleGroupoidResolution

/-- Postcompose a representative of the given arrow class, preserving its square. -/
private theorem cartesianWhiskerRightOfPullbacks {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] (F : C ⟶ D)
    (pres : ∀ {q : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C},
      IsPullbackSquare q → IsPullbackSquare (q ≫ F))
    {a b : (Δ[1] : SSet.{u}) ⟶ C} {s : functorHomotopyObj a ⟶ functorHomotopyObj b}
    (hs : IsCartesianHom (arrowEndpoint C 1) s) :
    IsCartesianHom (arrowEndpoint D 1) (natTransWhiskerRight F rfl rfl s) := by
  obtain ⟨q, rfl⟩ := exists_natTransHom_eq s
  rw [natTransWhiskerRight_natTransHom F rfl rfl q (homotopyPostcomp F q) rfl,
    cartesianClass26]
  exact pres ((cartesianClass26 q).1 hs)


variable {X Y : SSet.{u + 1}} (f : GeometricMorphism.{u, u + 1} Y X)
    {ρ α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})}
    {p : (Δ[1] : SSet.{u + 2}) ⟶ (largeSheaves.{u} X : SSet.{u + 2})}

/-- HTT 6.3.5.25, p. 631. Paste the inverse image of the chosen pullback
with the actual base-change square supplied by universality. -/
private theorem lTopTransportCartesian (hu : IsUniversalLTopSheafMorphism α)
    {s : functorHomotopyObj p ⟶ functorHomotopyObj (α ≫ lTopSheafRestriction f.targetTopos)}
    (hs : IsCartesianHom (arrowEndpoint (largeSheaves.{u} X : SSet) 1) s) :
    let L := (largeGeometricMorphism f).inverseImage
    let H := lTopBaseChangeComparisonHomotopy f
    IsCartesianHom (arrowEndpoint (largeSheaves.{u} Y : SSet) 1)
      (natTransWhiskerRight L rfl rfl s ≫ natTransHom (homotopyPrecomp α H)) := by
  intro L H
  let D := (largeSheaves.{u} Y : SSet.{u + 2})
  have : ((ihom (Δ[1] : SSet.{u + 2})).obj D).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have : InnerFibration (arrowEndpoint D 1) := arrowTarget_innerFibration
  have hθ : IsCartesianHom (arrowEndpoint D 1) (natTransHom (homotopyPrecomp α H)) := by
    rw [cartesianClass26, lTopArrowComparison_h]
    exact (isUniversalLTopSheafMorphism_iff α).1 hu X Y f
  exact (IsCartesianHom.comp_iff hθ).2 (cartesianWhiskerRightOfPullbacks L
    (isPullbackSquare_postcomp_of_isLeftExact (largeGeometricMorphism f).leftExact) hs)


variable (B : functorHomotopyObj ρ ⟶ functorHomotopyObj α)
    (c : functorHomotopyObj p ⟶ functorHomotopyObj (ρ ≫ lTopSheafRestriction f.targetTopos))
    (s : functorHomotopyObj p ⟶ functorHomotopyObj (α ≫ lTopSheafRestriction f.targetTopos))
    (h : c ≫ natTransWhiskerRight (lTopSheafRestriction f.targetTopos) rfl rfl B = s)
    (hρ : IsUniversalLTopSheafMorphism ρ) (hα : IsUniversalLTopSheafMorphism α)
    (hc : IsCartesianHom (arrowEndpoint (largeSheaves.{u} X : SSet) 1) c)
    (hs : IsCartesianHom (arrowEndpoint (largeSheaves.{u} X : SSet) 1) s)

include h hρ hα hc hs

/-- The transported chart and its composite with the restriction of B are
Cartesian. The outer face is the transport of the given square s. -/
private theorem lTopTransportCartesianFaces :
    let L := (largeGeometricMorphism f).inverseImage
    let H := lTopBaseChangeComparisonHomotopy f
    let K := natTransWhiskerRight L rfl rfl c ≫ natTransHom (homotopyPrecomp ρ H)
    let π := arrowEndpoint (largeSheaves.{u} Y : SSet) 1
    IsCartesianHom π K ∧
      IsCartesianHom π (K ≫ natTransWhiskerRight (lTopSheafRestriction f.sourceTopos) rfl rfl B) := by
  refine ⟨lTopTransportCartesian f hρ hc, ?_⟩
  rw [lTopArrowTransport f B c s h]
  exact lTopTransportCartesian f hα hs


/-- Evaluate the two faces at V, keeping the evaluated comparison as the
second factor of the outer face for the fiber test of HTT 6.3.5.25. -/
private theorem lTopTransportCartesianFacesAt (V : Y _⦋0⦌) :
    let L := (largeGeometricMorphism f).inverseImage
    let H := lTopBaseChangeComparisonHomotopy f
    let K := natTransWhiskerRight L rfl rfl c ≫ natTransHom (homotopyPrecomp ρ H)
    let b := natTransWhiskerRight (lTopSheafRestriction f.sourceTopos) rfl rfl B
    let ev := evalLargeSheaf Y V
    let π := arrowEndpoint spaces.{u + 1} 1
    IsCartesianHom π (natTransWhiskerRight ev rfl rfl K) ∧
      IsCartesianHom π (natTransWhiskerRight ev rfl rfl K ≫ natTransWhiskerRight ev rfl rfl b) := by
  intro L H K b ev π
  obtain ⟨left, outer⟩ := lTopTransportCartesianFaces f B c s h hρ hα hc hs
  refine ⟨cartesianWhiskerRightOfPullbacks ev (isPullbackSquare_comp_evalLargeSheaf Y V) left, ?_⟩
  rw [← natTransWhiskerRight_comp ev rfl rfl rfl K b]
  exact cartesianWhiskerRightOfPullbacks ev (isPullbackSquare_comp_evalLargeSheaf Y V) outer


end HigherToposTheory.EtaleGroupoidResolution

end

section
open CategoryTheory Opposite SSet
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.SliceClassification
open HigherToposTheory.EtaleRepresentableUniversal
  (evalNatTrans evalNatTrans_comp evalNatTrans_natTransHom evalNatTrans_natTransWhiskerRight)
open scoped Simplicial

universe u

namespace HigherToposTheory.EtaleGroupoidResolution

local notation "mk₀" => SSet.HomotopyCategory.mk

/-- For literal postcomposition both endpoint identifications are identities. -/
private theorem evalPostcompComponent {I C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (F : C ⟶ D) {p q : I ⟶ C} (s : functorHomotopyObj p ⟶ functorHomotopyObj q)
    (i : I _⦋0⦌) :
    evalNatTrans (natTransWhiskerRight F rfl rfl s) i =
      (mapHomotopyCategory F).map (evalNatTrans s i) := by
  refine (evalNatTrans_natTransWhiskerRight F rfl rfl s i).trans ?_
  change 𝟙 _ ≫ (mapHomotopyCategory F).map (evalNatTrans s i) ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id]


/-- Evaluate the transported square and then the change of evaluation at i.
The endpoint identifications let the section and its transport be the original edges. -/
private theorem evalTransportComponent {I C D D' Z : SSet.{u}}
    [D.Quasicategory] [D'.Quasicategory] [Z.Quasicategory]
    {R : C ⟶ D} {L : D ⟶ D'} {S : C ⟶ D'} {ev : D' ⟶ Z} {E : C ⟶ Z}
    (θ : SSet.Homotopy (R ≫ L) S) (H : SSet.Homotopy (S ≫ ev) E)
    {p : I ⟶ D} {α : I ⟶ C}
    (s : functorHomotopyObj p ⟶ functorHomotopyObj (α ≫ R)) (i : I _⦋0⦌)
    {t : D _⦋0⦌} {G : C _⦋0⦌} (hp : p.app (op ⦋0⦌) i = t) (ha : α.app (op ⦋0⦌) i = G)
    {η : Edge t (R.app (op ⦋0⦌) G)}
    (hs : eqToHom (congrArg mk₀ hp.symm) ≫ evalNatTrans s i ≫
      eqToHom (congrArg (fun x ↦ mk₀ (R.app (op ⦋0⦌) x)) ha) = homMk η)
    {bot : Edge (L.app (op ⦋0⦌) t) (S.app (op ⦋0⦌) G)}
    (hb : homMk bot = homMk (η.map L) ≫ homMk (homEdge θ G)) :
    eqToHom (congrArg (fun x ↦ mk₀ ((L ≫ ev).app (op ⦋0⦌) x)) hp.symm) ≫
      evalNatTrans (natTransWhiskerRight ev rfl rfl
        (natTransWhiskerRight L rfl rfl s ≫ natTransHom (homotopyPrecomp α θ)) ≫
          natTransHom (homotopyPrecomp α H)) i ≫
      eqToHom (congrArg (fun x ↦ mk₀ (E.app (op ⦋0⦌) x)) ha) =
        homMk (bot.map ev) ≫ homMk (homEdge H G) := by
  subst t G
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hs
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rw [evalNatTrans_comp, evalPostcompComponent, evalNatTrans_comp, evalPostcompComponent,
    evalNatTrans_natTransHom, homEdge_homotopyPrecomp, evalNatTrans_natTransHom,
    homEdge_homotopyPrecomp, hs, mapHomotopyCategory_map_homMk, ← hb,
    mapHomotopyCategory_map_homMk]


/-- A specified edge representing the two-factor class selects the same component.
Its source may be presented by an equal vertex. -/
private theorem pointOfBottomClass {a b c t : spaces.{u} _⦋0⦌}
    (r : Edge a b) (k : Edge b c) (y : (spaces.vertexEquiv c).obj _⦋0⦌)
    (hy : ∀ pt, mapπ₀ (spacesHom k).hom (mapπ₀ (spacesHom r).hom pt) = π₀.mk y)
    (tg : Edge t c) (ht : a = t)
    (he : eqToHom (congrArg mk₀ ht) ≫ homMk tg = homMk r ≫ homMk k) :
    ∀ m, mapπ₀ (spacesHom tg).hom m = π₀.mk y := by
  subst t
  rw [eqToHom_refl, Category.id_comp] at he
  intro m
  rw [← spacesπ₀_map_homMk, he, Functor.map_comp]
  have hm := hy m
  rw [← spacesπ₀_map_homMk, ← spacesπ₀_map_homMk] at hm
  exact hm


open LargeUniverseToposSheaves LTopUniversalSheafMorphisms
open EtaleRepresentabilityTransport (edgeTgt evalLargeSheaf)
open EtaleRepresentabilityAssembly (EtaleFiberData EtaleTransportData)

variable {X Y : SSet.{u + 1}} (f : GeometricMorphism.{u, u + 1} Y X)
    {α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})}
    {tX : (largeSheaves.{u} X : SSet.{u + 2}) _⦋0⦌}
    {η : Edge tX ((lTopSheafRestriction f.targetTopos).app (op ⦋0⦌) (edgeTgt α))}
    {d : EtaleFiberData α f.targetTopos tX η} (tr : EtaleTransportData α f d)
    (V : Y _⦋0⦌) {E : (lTopSheaves.{u} : SSet.{u + 2}) ⟶ spaces.{u + 1}}
    (H : SSet.Homotopy (lTopSheafRestriction f.sourceTopos ≫ evalLargeSheaf Y V) E)
    {p : (Δ[1] : SSet.{u + 2}) ⟶ (largeSheaves.{u} X : SSet.{u + 2})}
    (s : functorHomotopyObj p ⟶ functorHomotopyObj (α ≫ lTopSheafRestriction f.targetTopos))
    (hp : edgeVertex p 1 = tX)
    (hs : eqToHom (congrArg mk₀ hp.symm) ≫ evalNatTrans s (stdSimplex.obj₀Equiv.symm 1) ≫
      eqToHom (congrArg (fun x ↦ mk₀ ((lTopSheafRestriction f.targetTopos).app (op ⦋0⦌) x))
        (edge_δ_zero α).symm) = homMk η)

include hs

/-- HTT 6.3.5.25, p. 631. The bottom of the evaluated outer face is the
transport of the fixed section followed by the chosen change of evaluation. -/
private theorem lTopBottomComponent :
    let L := (largeGeometricMorphism f).inverseImage
    let θ := lTopBaseChangeComparisonHomotopy f
    let ev := evalLargeSheaf Y V
    eqToHom (congrArg (fun x ↦ mk₀ ((L ≫ ev).app (op ⦋0⦌) x)) hp.symm) ≫
      evalNatTrans (natTransWhiskerRight ev rfl rfl
        (natTransWhiskerRight L rfl rfl s ≫ natTransHom (homotopyPrecomp α θ)) ≫
          natTransHom (homotopyPrecomp α H)) (stdSimplex.obj₀Equiv.symm 1) ≫
      eqToHom (congrArg (fun x ↦ mk₀ (E.app (op ⦋0⦌) x)) (edge_δ_zero α).symm) =
        homMk (tr.botComp.map ev) ≫ homMk (homEdge H (edgeTgt α)) :=
  evalTransportComponent (lTopBaseChangeComparisonHomotopy f) H s (stdSimplex.obj₀Equiv.symm 1) hp
    (edge_δ_zero α).symm hs tr.homMk_botComp


/-- The two-factor point test for this transport gives the component of the
actual bottom edge of any representative of the same outer class. -/
private theorem lTopBottomPoint
    (y : (spaces.vertexEquiv (E.app (op ⦋0⦌) (edgeTgt α))).obj _⦋0⦌)
    (hy : ∀ pt, mapπ₀ (spacesHom (homEdge H (edgeTgt α))).hom
      (mapπ₀ (spacesHom (tr.botComp.map (evalLargeSheaf Y V))).hom pt) = π₀.mk y)
    {t : spaces.{u + 1} _⦋0⦌} (tg : Edge t (E.app (op ⦋0⦌) (edgeTgt α)))
    (ht : ((largeGeometricMorphism f).inverseImage ≫ evalLargeSheaf Y V).app (op ⦋0⦌) tX = t)
    (he :
      let L := (largeGeometricMorphism f).inverseImage
      let θ := lTopBaseChangeComparisonHomotopy f
      let ev := evalLargeSheaf Y V
      eqToHom (congrArg mk₀ ht) ≫ homMk tg =
        eqToHom (congrArg (fun x ↦ mk₀ ((L ≫ ev).app (op ⦋0⦌) x)) hp.symm) ≫
          evalNatTrans (natTransWhiskerRight ev rfl rfl
            (natTransWhiskerRight L rfl rfl s ≫ natTransHom (homotopyPrecomp α θ)) ≫
              natTransHom (homotopyPrecomp α H)) (stdSimplex.obj₀Equiv.symm 1) ≫
          eqToHom (congrArg (fun x ↦ mk₀ (E.app (op ⦋0⦌) x)) (edge_δ_zero α).symm)) :
    ∀ m, mapπ₀ (spacesHom tg).hom m = π₀.mk y :=
  pointOfBottomClass (tr.botComp.map (evalLargeSheaf Y V)) (homEdge H (edgeTgt α))
    y hy tg ht (he.trans (lTopBottomComponent f tr V H s hp hs))


end HigherToposTheory.EtaleGroupoidResolution

end

section
open CategoryTheory SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories (arrowEndpoint)
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.SliceClassification
open HigherToposTheory.EtaleRepresentableUniversal (IsRepresentableByEtaleMorphism)
open scoped Simplicial

universe u

namespace HigherToposTheory.EtaleGroupoidResolution

/-- HTT 6.3.5.25, pp. 630–631. The upper map of the chosen square is an
equivalence if it is so at every topos. Together with the lower equivalence
this transports the given étale presentation along the very same square. -/
private theorem representedOfVertexEquivalences25
    {ρ α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})}
    (B : Edge (functionSpaceVertexEquiv _ _ ρ) (functionSpaceVertexEquiv _ _ α))
    (hρ : IsRepresentableByEtaleMorphism ρ)
    (h1 : IsIso (homMk (B.map (arrowEndpoint _ 1))))
    (h0 : ∀ v : (LTop.{u} : SSet.{u + 2}) _⦋0⦌,
      IsIso (homMk ((B.map (arrowEndpoint _ 0)).map
        (lTopSheaves.{u}.ι ≫ evalAtVertex v spaces.{u + 1})))) :
    IsRepresentableByEtaleMorphism α := by
  have hβ : IsIso (homMk (B.map (arrowEndpoint _ 0))) := by
    have : ((ihom (LTop.{u} : SSet.{u + 2})).obj spaces.{u + 1}).Quasicategory :=
      functorSimplicialSet_quasicategory _ _
    refine isIso_homMk_of_fullSubcategory_ι (A := lTopSheaves.{u}) ?_ _ ?_
    · unfold lTopSheaves UniversalToposSheafMorphisms.sheavesOnLTop
      exact ⟨_, rfl⟩
    exact (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_homMk_iff _).2 h0
  have hB : IsIso (homMk B) := isIso_arrowHom (homMk B) hβ h1
  have h : AreHomotopic ρ α := by
    rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
    exact ⟨@asIso _ _ _ _ (homMk B) hB⟩
  obtain ⟨X, Y, π, hπ, e⟩ := hρ
  exact ⟨X, Y, π, hπ, h.symm.trans e⟩


end HigherToposTheory.EtaleGroupoidResolution

end
