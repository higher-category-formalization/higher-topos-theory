module

import HigherToposTheory.Chapter7.WielandStalkComponents
import HigherToposTheory.Chapter7.OrdinarySiteSheaves
import HigherToposTheory.Chapter6.LocalicSheafEquivalence
import all HigherToposTheory.Chapter6.GeometricMorphismCategories

open CategoryTheory Limits Opposite SSet
open HigherToposTheory HigherToposTheory.WielandProfiniteSite
open HigherToposTheory.OrdinarySiteSheaves HigherToposTheory.OrdinaryTruncatedPresheaves
open HigherToposTheory.HomotopyCategorySheaves
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace Examples.WielandSpaceStalk

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable (p : ℕ) [Fact p.Prime]

private abbrev I := WielandObj p

/-- The discrete space presheaf represented by the finite orbit is an actual sheaf.
Both coordinate functors are tracked through their own ordinary equivalences. -/
private theorem orbit_mem (Y : I p) : discretePresheaf (yoneda.obj Y) ∈
    (wielandInfinitySheaves p).obj (op ⦋0⦌) := by
  let O := I p
  let J := ordinaryTopologyOnHomotopy O (wielandTopology p)
  let E := nerveOrdinaryEquivalence O
  let A := coordinateEquivalence O
  have hT : IsTruncatedObject 0 (discretePresheaf (yoneda.obj Y)) := isTruncatedObject_discretePresheaf _
  apply (SiteSheaves.mem_sheavesOnSite_iff _ _).2
  change LocalEquivalences.IsLocal (SiteSheaves.coveringSubobjectMaps (topology O J)) _
  apply (isLocal_iff_ordinarySheaf O J hT).2
  let X := E.functor.obj (A.inverse.obj Y)
  have coord : (coordinates O).op ⋙ yoneda.obj Y ≅ E.functor.op ⋙ yoneda.obj X := by
    rw [← coordinateEquivalence_functor]
    refine NatIso.ofComponents (fun c ↦ ((A.toAdjunction.homEquiv c.unop Y).trans
      (E.fullyFaithfulFunctor.homEquiv)).toIso) ?_
    intro c d g
    ext t
    change E.functor.map ((A.toAdjunction.homEquiv _ _) (A.functor.map g.unop ≫ t)) =
      E.functor.map g.unop ≫ E.functor.map ((A.toAdjunction.homEquiv _ _) t)
    rw [A.toAdjunction.homEquiv_naturality_left, Functor.map_comp]
  let e := Functor.isoWhiskerLeft (coordinates O).op (presheafπ₀DiscretePresheafIso (yoneda.obj Y))
  apply (Presheaf.isSheaf_of_iso_iff (e ≪≫ coord)).2
  have hJ : J = E.functor.inducedTopology (wielandTopology p) := transportedTopology_eq_induced E _
  rw [hJ]
  exact E.functor.op_comp_isSheaf _ _ ((wielandTopology p).yoneda.obj X)

private abbrev orb (n : ℕ) : I p := ⟨n⟩

private def orbitSheaf (n : ℕ) : (wielandInfinitySheaves p : SSet.{1}) _⦋0⦌ :=
  ⟨discretePresheaf (yoneda.obj (orb p n)), orbit_mem p _⟩

/-- Evaluation at zero is a cocone since every restriction uses a projection with
zero translation. -/
private def orbitCocone (n : ℕ) : Cocone (projectionTowerOp p ⋙ yoneda.obj (orb p n)) where
  pt := ZMod (p ^ n)
  ι :=
    { app k := ↾fun f ↦ f.toFun 0
      naturality := by
        intro k m g
        ext f
        change ((proj (p := p) (leOfHom g)) ≫ f).toFun 0 = f.toFun 0
        rw [comp_toFun, proj_zero] }

private def orbitColimit (n : ℕ) : IsColimit (orbitCocone p n) where
  desc s := ↾fun a ↦ s.ι.app n (translate n a)
  fac s k := by
    ext f
    let h : n ≤ k := le_of_hom f
    have w := ConcreteCategory.congr_hom (s.w (homOfLE h)) (translate n (f.toFun 0))
    change s.ι.app k (proj (p := p) h ≫ translate n (f.toFun 0)) = _ at w
    change s.ι.app n (translate n (f.toFun 0)) = s.ι.app k f
    exact w.symm.trans (congrArg (s.ι.app k) (hom_eq_proj_comp_translate f).symm)
  uniq s m hm := by
    ext a
    have h := ConcreteCategory.congr_hom (hm n) (translate n a)
    change m ((translate (p := p) n a).toFun 0) = _ at h
    rwa [translate_zero_apply] at h

private abbrev orbitComponents (n : ℕ) :=
  presheafπ₀DiscretePresheafIso (yoneda.obj (orb p n))

/-- On the discrete orbit sheaf the components of the literal space stalk are the
original residue classes modulo the indicated power of p. -/
noncomputable def finiteOrbitStalk (n : ℕ) :
    spacesπ₀.obj (.mk ((spaceStalk p).app (op ⦋0⦌) (orbitSheaf p n))) ≅ ZMod (p ^ n) :=
  (isColimit_spaceStalkCocone p (orbitSheaf p n)).coconePointsIsoOfNatIso
    (orbitColimit p n) (Functor.isoWhiskerLeft (projectionTowerOp p) (orbitComponents p n))

private theorem finiteOrbitStalk_ι (n k : ℕ)
    (x : ((presheafπ₀ (I p)).obj (.mk (orbitSheaf p n).val)).obj (op ⟨k⟩)) :
    (finiteOrbitStalk p n).hom (spaceStalkStageι p (orbitSheaf p n) k x) =
      (((orbitComponents p n).hom.app (op ⟨k⟩)) x).toFun 0 := by
  let h := (isColimit_spaceStalkCocone p (orbitSheaf p n)).comp_coconePointsIsoOfNatIso_hom
    (orbitColimit p n) (Functor.isoWhiskerLeft (projectionTowerOp p) (orbitComponents p n)) k
  exact ConcreteCategory.congr_hom h x

/-- The original translation of a finite orbit induces an actual endomorphism of
the space sheaf. On its space-stalk components it adds the given residue. -/
theorem translation_on_stalk (n : ℕ) (a : ZMod (p ^ n)) :
    ∃ f : Edge (orbitSheaf p n) (orbitSheaf p n),
      ∀ x, (finiteOrbitStalk p n).hom (spacesπ₀.map (homMk (f.map (spaceStalk p))) x) =
        (finiteOrbitStalk p n).hom x + a := by
  let F := orbitSheaf p n
  let e := orbitComponents p n
  let τ := e.hom ≫ yoneda.map (translate (p := p) n a) ≫ e.inv
  obtain ⟨f₀, hf₀⟩ := (bijective_presheafπ₀_map F.val F.val (isTruncatedObject_discretePresheaf _)).2 τ
  let : (presheaves (nerve (I p))).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨g, hg⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom f₀
  let E := fullSubcategoryEdgeEquiv
    (fun z ↦ LocalEquivalences.IsLocal (SiteSheaves.coveringSubobjectMaps (wielandInfinityTopology p))
      (HomotopyCategory.objEquiv z)) F F
  let f := E.symm g
  have hfg : f.map (wielandInfinitySheaves p).ι = g := E.apply_symm_apply g
  have hf : (presheafπ₀ (I p)).map (homMk (f.map (wielandInfinitySheaves p).ι)) = τ := by
    rw [hfg, hg]
    exact hf₀
  refine ⟨f, fun x ↦ ?_⟩
  obtain ⟨k, z, hz⟩ := Types.jointly_surjective_of_isColimit (isColimit_spaceStalkCocone p F) x
  change spaceStalkStageι p F k z = x at hz
  rw [← hz]
  have h := ConcreteCategory.congr_hom (spaceStalkStageι_naturality p f k) z
  change spacesπ₀.map (homMk (f.map (spaceStalk p))) (spaceStalkStageι p F k z) =
    spaceStalkStageι p F k (((presheafπ₀ (I p)).map _).app _ z) at h
  have hτ := ConcreteCategory.congr_hom (NatTrans.congr_app hf (op (orb p k))) z
  have step := h.trans (congrArg (spaceStalkStageι p F k) hτ)
  refine (congrArg (finiteOrbitStalk p n).hom step).trans ?_
  refine (finiteOrbitStalk_ι p n k _).trans ?_
  refine Eq.trans ?_ (congrArg (fun b ↦ b + a) (finiteOrbitStalk_ι p n k z).symm)
  let z' : orb p k ⟶ orb p n := (e.hom.app (op (orb p k))) z
  let t : orb p k ⟶ orb p n := z' ≫ translate (p := p) n a
  have he : e.hom.app (op (orb p k)) (e.inv.app (op (orb p k)) t) = t :=
    (e.app (op (orb p k))).toEquiv.apply_symm_apply t
  change (e.hom.app (op (orb p k)) (e.inv.app (op (orb p k)) t)).toFun 0 = z'.toFun 0 + a
  exact (congrArg (fun g : orb p k ⟶ orb p n ↦ g.toFun 0) he).trans
    ((comp_toFun z' (translate n a) 0).trans (translate_toFun n a _))

/-- The translation by one on the two-element orbit moves a component of the actual
stalk. An implementation replacing all translations by identities fails this test. -/
example : letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    ∃ (f : Edge (orbitSheaf 2 1) (orbitSheaf 2 1)) (x : spacesπ₀.obj (.mk
      ((spaceStalk 2).app (op ⦋0⦌) (orbitSheaf 2 1)))),
      spacesπ₀.map (homMk (f.map (spaceStalk 2))) x ≠ x := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨f, hf⟩ := translation_on_stalk 2 1 1
  let x := (finiteOrbitStalk 2 1).inv 0
  refine ⟨f, x, fun h ↦ ?_⟩
  have eq := hf x
  rw [h] at eq
  have hx : (finiteOrbitStalk 2 1).hom x = 0 := ConcreteCategory.congr_hom (finiteOrbitStalk 2 1).inv_hom_id 0
  rw [hx, zero_add] at eq
  exact zero_ne_one eq

end
end Examples.WielandSpaceStalk
