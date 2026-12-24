module

public import HigherToposTheory.Chapter4.JoinMappingBridge
public import HigherToposTheory.Chapter1.MappingSpaces
import HigherToposTheory.Chapter1.Quasicategories
import HigherToposTheory.Chapter2.JoinedAnodyneExtensions
import HigherToposTheory.Chapter4.CofinalComposition
import all HigherToposTheory.Chapter4.JoinParameterComparison
import all HigherToposTheory.Chapter4.NaturalJoinMappingComparison
import LeanFormalizations.Quasicategories.FibrationDuality
import LeanFormalizations.Quasicategories.OvercategoryOpposite
import LeanFormalizations.Quasicategories.SimplicialJoinSubcomplexPushout
import LeanFormalizations.Quasicategories.SimplicialJoinDegreewise
import LeanFormalizations.Quasicategories.SimplicialJoinMonomorphisms
import all LeanFormalizations.Quasicategories.SimplicialJoin
import all LeanFormalizations.Quasicategories.AugmentedOrdinalVertices
import all LeanFormalizations.Quasicategories.JoinCutIndex
import all LeanFormalizations.Quasicategories.MappingSpaceCylinderComparison
import all LeanFormalizations.Quasicategories.JoinExtensionsAdjunction
import all LeanFormalizations.Quasicategories.RepresentableColimitCocones

/-!
# Structural properties of the join mapping bridge

This module establishes the two remaining structural properties of the two-object
bridge `D = joinMappingBridge p q` of [HTT Remark 4.1.1.6, April 9, 2017,
printed p. 225](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=243):

1. **Dual mapping-space identification**:
   - `joinRightMappingOpIsoBridgeOpRightMapping`:
     `(joinRightMapping p q).op ≅ rightMappingSpace (op y) (op x)` in `D.op`,
     strictly natural in `(K, L, C, p, q)`.
   - `joinRightMappingIsoBridgeLeftMapping`:
     `joinRightMapping p q ≅ leftMappingSpace x y` in `D`, strictly natural in
     `(K, L, C, p, q)`.
2. **Quasicategory property**:
   - `quasicategory_joinMappingBridge`: if `C` is a quasicategory, then `D` is a
     quasicategory (proved by inner horn filling using HTT Lemma 2.1.2.3 on
     `(K × Λ^a_i) ⋆ (L × Δ^b) ∪ (K × Δ^a) ⋆ (L × ∂Δ^b) ⟶ (K × Δ^a) ⋆ (L × Δ^b)`
     and opposite duality `joinMappingBridgeOpIso`).
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

section RightMappingIdentification

variable {K L C K' L' C' : SSet.{u}} (p : K ⟶ C) (q : L ⟶ C)

private theorem opFunctorCompOpFunctorIso_hom_nat {X Y : SSet.{u}} (f : X ⟶ Y) :
    SSet.opFunctor.map (SSet.opFunctor.map f) ≫ SSet.opFunctorCompOpFunctorIso.hom.app Y =
      SSet.opFunctorCompOpFunctorIso.hom.app X ≫ f :=
  SSet.opFunctorCompOpFunctorIso.hom.naturality f

private theorem opFunctorCompOpFunctorIso_inv_nat {X Y : SSet.{u}} (f : X ⟶ Y) :
    f ≫ SSet.opFunctorCompOpFunctorIso.inv.app Y =
      SSet.opFunctorCompOpFunctorIso.inv.app X ≫ SSet.opFunctor.map (SSet.opFunctor.map f) :=
  SSet.opFunctorCompOpFunctorIso.inv.naturality f

private theorem joinLeftMappingChange_eq_op_joinRightMappingChange
    (a : K' ⟶ K) (b : L' ⟶ L) (c : C ⟶ C')
    {p' : K' ⟶ C'} {q' : L' ⟶ C'} (hp : a ≫ p ≫ c = p') (hq : b ≫ q ≫ c = q') :
    joinLeftMappingChange p q a b c hp hq =
      SSet.opFunctor.map (joinRightMappingChange
        (SSet.opFunctor.map q) (SSet.opFunctor.map p)
        (SSet.opFunctor.map b) (SSet.opFunctor.map a) (SSet.opFunctor.map c)
        (by rw [← Functor.map_comp, ← Functor.map_comp, hq])
        (by rw [← Functor.map_comp, ← Functor.map_comp, hp])) := by
  let T := joinLeftMapping p q
  let g := SSet.opFunctor.map (joinRightMappingChange
    (SSet.opFunctor.map q) (SSet.opFunctor.map p)
    (SSet.opFunctor.map b) (SSet.opFunctor.map a) (SSet.opFunctor.map c)
    (by rw [← Functor.map_comp, ← Functor.map_comp, hq])
    (by rw [← Functor.map_comp, ← Functor.map_comp, hp]))
  apply (joinLeftMappingHomEquiv p' q' T).injective
  apply Subtype.ext
  have hL : (joinLeftMappingHomEquiv p' q' T (joinLeftMappingChange p q a b c hp hq)).val =
      simplicialJoinBifunctor.map ((𝟙 T ⊗ₘ a) ×ₘ b) ≫
        (joinLeftMappingHomEquiv p q T (𝟙 T)).val ≫ c := by
    rw [← Category.id_comp (joinLeftMappingChange p q a b c hp hq), joinLeftMappingChange_probe]
  apply SSet.opEquivalence.fullyFaithfulFunctor.map_injective
  change SSet.opFunctor.map _ = SSet.opFunctor.map _
  apply (cancel_epi (reverseProbeJoin K' L' T).hom).1
  have hR_opp : (reverseProbeJoin K' L' T).hom ≫
      SSet.opFunctor.map (joinLeftMappingHomEquiv p' q' T g).val =
      (leftProbeOpposite p' q' T (joinLeftMappingHomEquiv p' q' T g)).val :=
    (leftProbeOpposite_apply p' q' T (joinLeftMappingHomEquiv p' q' T g)).symm
  rw [hL, hR_opp]
  have h1 : (leftProbeOpposite p' q' T (joinLeftMappingHomEquiv p' q' T g)).val =
      (joinRightMappingHomEquiv_native (SSet.opFunctor.map q') (SSet.opFunctor.map p') T.op
        (probeOppositeEquiv T _ g)).val := by
    simp only [joinLeftMappingHomEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
  have h2 : (leftProbeOpposite p q T (joinLeftMappingHomEquiv p q T (𝟙 T))).val =
      (joinRightMappingHomEquiv_native (SSet.opFunctor.map q) (SSet.opFunctor.map p) T.op
        (probeOppositeEquiv T _ (𝟙 T))).val := by
    simp only [joinLeftMappingHomEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
  rw [h1]
  have hprobe : probeOppositeEquiv T _ g =
      probeOppositeEquiv T _ (𝟙 T) ≫ joinRightMappingChange
        (SSet.opFunctor.map q) (SSet.opFunctor.map p)
        (SSet.opFunctor.map b) (SSet.opFunctor.map a) (SSet.opFunctor.map c)
        (by rw [← Functor.map_comp, ← Functor.map_comp, hq])
        (by rw [← Functor.map_comp, ← Functor.map_comp, hp]) := by
    rw [← probeOppositeEquiv_comp, Category.id_comp]
  rw [hprobe]
  have hnat : (joinRightMappingHomEquiv_native (SSet.opFunctor.map q') (SSet.opFunctor.map p') T.op
      (probeOppositeEquiv T _ (𝟙 T) ≫ joinRightMappingChange
        (SSet.opFunctor.map q) (SSet.opFunctor.map p)
        (SSet.opFunctor.map b) (SSet.opFunctor.map a) (SSet.opFunctor.map c)
        (by rw [← Functor.map_comp, ← Functor.map_comp, hq])
        (by rw [← Functor.map_comp, ← Functor.map_comp, hp]))).val =
      simplicialJoinBifunctor.map (SSet.opFunctor.map b ×ₘ
          (SSet.opFunctor.map a ⊗ₘ 𝟙 T.op)) ≫
        (joinRightMappingHomEquiv_native (SSet.opFunctor.map q) (SSet.opFunctor.map p) T.op
          (probeOppositeEquiv T _ (𝟙 T))).val ≫ SSet.opFunctor.map c := by
    have hr := joinRightMappingChange_probe
      (SSet.opFunctor.map q) (SSet.opFunctor.map p)
      (SSet.opFunctor.map b) (SSet.opFunctor.map a) (SSet.opFunctor.map c)
      (by rw [← Functor.map_comp, ← Functor.map_comp, hq])
      (by rw [← Functor.map_comp, ← Functor.map_comp, hp])
      (probeOppositeEquiv T _ (𝟙 T))
    have hbraid : ∀ {A B D : SSet.{u}} (u : A ⟶ D) (v : B ⟶ D) (w : T.op ⟶ joinRightMapping u v),
        (joinRightMappingHomEquiv u v T.op w).val =
          (rightProbeJoin A B T.op).hom ≫ (joinRightMappingHomEquiv_native u v T.op w).val := by
      intro A B D u v w
      change ((rightProbeJoin A B T.op).hom ≫ (joinRightMappingHomEquiv_native u v T.op w).val) ≫
        𝟙 D = _
      exact Category.comp_id _
    rw [hbraid, hbraid] at hr
    apply (cancel_epi (rightProbeJoin L'.op K'.op T.op).hom).1
    have hcomm : simplicialJoinBifunctor.map (SSet.opFunctor.map b ×ₘ (𝟙 T.op ⊗ₘ SSet.opFunctor.map a)) ≫
        (rightProbeJoin L.op K.op T.op).hom =
      (rightProbeJoin L'.op K'.op T.op).hom ≫
        simplicialJoinBifunctor.map (SSet.opFunctor.map b ×ₘ (SSet.opFunctor.map a ⊗ₘ 𝟙 T.op)) := by
      change simplicialJoinBifunctor.map (SSet.opFunctor.map b ×ₘ (𝟙 T.op ⊗ₘ SSet.opFunctor.map a)) ≫
          simplicialJoinBifunctor.map (𝟙 L.op ×ₘ (β_ T.op K.op).hom) =
        simplicialJoinBifunctor.map (𝟙 L'.op ×ₘ (β_ T.op K'.op).hom) ≫
          simplicialJoinBifunctor.map (SSet.opFunctor.map b ×ₘ (SSet.opFunctor.map a ⊗ₘ 𝟙 T.op))
      rw [← Functor.map_comp, ← Functor.map_comp]
      apply congrArg simplicialJoinBifunctor.map
      apply Prod.hom_ext
      · simp
      · rfl
    rw [hr, ← Category.assoc, ← Category.assoc, hcomm, Category.assoc, Category.assoc]
  rw [hnat, ← h2]
  simp only [Functor.map_comp]
  rw [← Category.assoc (reverseProbeJoin K' L' T).hom,
    ← reverseProbeJoin_naturality_all a b (𝟙 T), SSet.opFunctor.map_id]
  simp only [Category.assoc, leftProbeOpposite_apply]

/-- Canonical strict isomorphism `(joinRightMapping p q).op ≅ joinLeftMapping q^op p^op`. -/
def joinRightMappingOpIsoJoinLeftMappingOp :
    (joinRightMapping p q).op ≅
      joinLeftMapping (SSet.opFunctor.map q) (SSet.opFunctor.map p) :=
  SSet.opFunctor.mapIso
    { hom := joinRightMappingChange p q
        (SSet.opFunctorCompOpFunctorIso.hom.app K)
        (SSet.opFunctorCompOpFunctorIso.hom.app L)
        (SSet.opFunctorCompOpFunctorIso.inv.app C)
        (by
          rw [← Category.assoc, ← opFunctorCompOpFunctorIso_hom_nat p, Category.assoc,
            Iso.hom_inv_id_app]
          exact Category.comp_id _)
        (by
          rw [← Category.assoc, ← opFunctorCompOpFunctorIso_hom_nat q, Category.assoc,
            Iso.hom_inv_id_app]
          exact Category.comp_id _)
      inv := joinRightMappingChange
        (SSet.opFunctor.map (SSet.opFunctor.map p))
        (SSet.opFunctor.map (SSet.opFunctor.map q))
        (SSet.opFunctorCompOpFunctorIso.inv.app K)
        (SSet.opFunctorCompOpFunctorIso.inv.app L)
        (SSet.opFunctorCompOpFunctorIso.hom.app C)
        (by
          rw [← Category.assoc, ← opFunctorCompOpFunctorIso_inv_nat p, Category.assoc,
            Iso.inv_hom_id_app]
          exact Category.comp_id _)
        (by
          rw [← Category.assoc, ← opFunctorCompOpFunctorIso_inv_nat q, Category.assoc,
            Iso.inv_hom_id_app]
          exact Category.comp_id _)
      hom_inv_id := by
        rw [joinRightMappingChange_comp]
        have hK : SSet.opFunctorCompOpFunctorIso.inv.app K ≫
            SSet.opFunctorCompOpFunctorIso.hom.app K = 𝟙 K :=
          SSet.opFunctorCompOpFunctorIso.inv_hom_id_app K
        have hL : SSet.opFunctorCompOpFunctorIso.inv.app L ≫
            SSet.opFunctorCompOpFunctorIso.hom.app L = 𝟙 L :=
          SSet.opFunctorCompOpFunctorIso.inv_hom_id_app L
        have hC : SSet.opFunctorCompOpFunctorIso.inv.app C ≫
            SSet.opFunctorCompOpFunctorIso.hom.app C = 𝟙 C :=
          SSet.opFunctorCompOpFunctorIso.inv_hom_id_app C
        simpa only [hK, hL, hC] using joinRightMappingChange_id p q
      inv_hom_id := by
        rw [joinRightMappingChange_comp]
        have hK : SSet.opFunctorCompOpFunctorIso.hom.app K ≫
            SSet.opFunctorCompOpFunctorIso.inv.app K = 𝟙 K.op.op :=
          SSet.opFunctorCompOpFunctorIso.hom_inv_id_app K
        have hL : SSet.opFunctorCompOpFunctorIso.hom.app L ≫
            SSet.opFunctorCompOpFunctorIso.inv.app L = 𝟙 L.op.op :=
          SSet.opFunctorCompOpFunctorIso.hom_inv_id_app L
        have hC : SSet.opFunctorCompOpFunctorIso.hom.app C ≫
            SSet.opFunctorCompOpFunctorIso.inv.app C = 𝟙 C.op.op :=
          SSet.opFunctorCompOpFunctorIso.hom_inv_id_app C
        simpa only [hK, hL, hC] using
          joinRightMappingChange_id (SSet.opFunctor.map (SSet.opFunctor.map p))
            (SSet.opFunctor.map (SSet.opFunctor.map q)) }

private theorem joinRightMappingOpIsoJoinLeftMappingOp_naturality
    (a : K' ⟶ K) (b : L' ⟶ L) (c : C ⟶ C')
    {p' : K' ⟶ C'} {q' : L' ⟶ C'} (hp : a ≫ p ≫ c = p') (hq : b ≫ q ≫ c = q') :
    SSet.opFunctor.map (joinRightMappingChange p q a b c hp hq) ≫
        (joinRightMappingOpIsoJoinLeftMappingOp p' q').hom =
      (joinRightMappingOpIsoJoinLeftMappingOp p q).hom ≫
        joinLeftMappingChange (SSet.opFunctor.map q) (SSet.opFunctor.map p)
          (SSet.opFunctor.map b) (SSet.opFunctor.map a) (SSet.opFunctor.map c)
          (by rw [← Functor.map_comp, ← Functor.map_comp, hq])
          (by rw [← Functor.map_comp, ← Functor.map_comp, hp]) := by
  rw [joinLeftMappingChange_eq_op_joinRightMappingChange]
  dsimp only [joinRightMappingOpIsoJoinLeftMappingOp, Functor.mapIso_hom]
  rw [← Functor.map_comp, ← Functor.map_comp, joinRightMappingChange_comp,
    joinRightMappingChange_comp]
  apply congrArg SSet.opFunctor.map
  have ha : SSet.opFunctorCompOpFunctorIso.hom.app K' ≫ a =
      SSet.opFunctor.map (SSet.opFunctor.map a) ≫ SSet.opFunctorCompOpFunctorIso.hom.app K :=
    (opFunctorCompOpFunctorIso_hom_nat a).symm
  have hb : SSet.opFunctorCompOpFunctorIso.hom.app L' ≫ b =
      SSet.opFunctor.map (SSet.opFunctor.map b) ≫ SSet.opFunctorCompOpFunctorIso.hom.app L :=
    (opFunctorCompOpFunctorIso_hom_nat b).symm
  have hc : c ≫ SSet.opFunctorCompOpFunctorIso.inv.app C' =
      SSet.opFunctorCompOpFunctorIso.inv.app C ≫ SSet.opFunctor.map (SSet.opFunctor.map c) :=
    opFunctorCompOpFunctorIso_inv_nat c
  congr 1

private theorem rightMappingSpaceMap_id {X : SSet.{u}} (x y : X _⦋0⦌) :
    rightMappingSpaceMap (𝟙 X) x y = 𝟙 (rightMappingSpace x y) := by
  apply (rightMappingSpaceHomEquiv (rightMappingSpace x y) x y).injective
  apply Subtype.ext
  have h := rightMappingSpaceMap_homEquiv (𝟙 X) x y (𝟙 (rightMappingSpace x y))
  rw [Category.id_comp, Category.comp_id] at h
  exact h

private theorem rightMappingSpaceMap_comp {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (x y : X _⦋0⦌) :
    rightMappingSpaceMap (f ≫ g) x y =
      rightMappingSpaceMap f x y ≫
        rightMappingSpaceMap g (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y) := by
  apply (rightMappingSpaceHomEquiv (rightMappingSpace x y)
    ((f ≫ g).app (op ⦋0⦌) x) ((f ≫ g).app (op ⦋0⦌) y)).injective
  apply Subtype.ext
  have hfg := rightMappingSpaceMap_homEquiv (f ≫ g) x y (𝟙 (rightMappingSpace x y))
  have hf := rightMappingSpaceMap_homEquiv f x y (𝟙 (rightMappingSpace x y))
  have hgf := rightMappingSpaceMap_homEquiv g (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)
    (rightMappingSpaceMap f x y)
  rw [Category.id_comp] at hfg hf
  exact hfg.trans ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g) hf.symm).trans hgf.symm))

private theorem rightMappingSpaceMap_eqToHom {X Y : SSet.{u}} (f : X ⟶ Y)
    {x x' y y' : X _⦋0⦌} (hx : x = x') (hy : y = y') :
    eqToHom (by rw [hx, hy]) ≫ rightMappingSpaceMap f x' y' =
      rightMappingSpaceMap f x y ≫ eqToHom (by rw [hx, hy]) := by
  subst hx; subst hy; simp

private theorem rightMappingSpaceMap_congr {X Y : SSet.{u}} {f g : X ⟶ Y} (h : f = g)
    (x y : X _⦋0⦌) :
    rightMappingSpaceMap f x y =
      rightMappingSpaceMap g x y ≫ eqToHom (by rw [h]) := by
  subst h; simp

private def rightMappingSpaceIsoOfIso {X Y : SSet.{u}} (e : X ≅ Y)
    {x y : X _⦋0⦌} {x' y' : Y _⦋0⦌}
    (hx : e.hom.app (op ⦋0⦌) x = x') (hy : e.hom.app (op ⦋0⦌) y = y') :
    rightMappingSpace x y ≅ rightMappingSpace x' y' where
  hom := rightMappingSpaceMap e.hom x y ≫ eqToHom (by rw [hx, hy])
  inv := rightMappingSpaceMap e.inv x' y' ≫
    eqToHom (by
      have hx' : e.inv.app (op ⦋0⦌) x' = x := by
        rw [← hx]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id (op ⦋0⦌)) x
      have hy' : e.inv.app (op ⦋0⦌) y' = y := by
        rw [← hy]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id (op ⦋0⦌)) y
      rw [hx', hy'])
  hom_inv_id := by
    rw [Category.assoc, ← Category.assoc (eqToHom _),
      rightMappingSpaceMap_eqToHom e.inv hx hy, Category.assoc,
      ← Category.assoc (rightMappingSpaceMap e.hom x y),
      ← rightMappingSpaceMap_comp, rightMappingSpaceMap_congr e.hom_inv_id, rightMappingSpaceMap_id,
      Category.id_comp]
    simp only [eqToHom_trans, eqToHom_refl]
  inv_hom_id := by
    have hx' : e.inv.app (op ⦋0⦌) x' = x := by
      rw [← hx]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id (op ⦋0⦌)) x
    have hy' : e.inv.app (op ⦋0⦌) y' = y := by
      rw [← hy]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id (op ⦋0⦌)) y
    rw [Category.assoc, ← Category.assoc (eqToHom _),
      rightMappingSpaceMap_eqToHom e.hom hx' hy', Category.assoc,
      ← Category.assoc (rightMappingSpaceMap e.inv x' y'),
      ← rightMappingSpaceMap_comp, rightMappingSpaceMap_congr e.inv_hom_id, rightMappingSpaceMap_id,
      Category.id_comp]
    simp only [eqToHom_trans, eqToHom_refl]

private theorem rightMappingSpaceIsoOfIso_naturality {X₁ Y₁ X₂ Y₂ : SSet.{u}}
    (e₁ : X₁ ≅ Y₁) (e₂ : X₂ ≅ Y₂) (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂) (hfg : f ≫ e₂.hom = e₁.hom ≫ g)
    {x₁ y₁ : X₁ _⦋0⦌} {x₂ y₂ : X₂ _⦋0⦌} {u₁ v₁ : Y₁ _⦋0⦌} {u₂ v₂ : Y₂ _⦋0⦌}
    (hx₁ : e₁.hom.app (op ⦋0⦌) x₁ = u₁) (hy₁ : e₁.hom.app (op ⦋0⦌) y₁ = v₁)
    (hx₂ : e₂.hom.app (op ⦋0⦌) x₂ = u₂) (hy₂ : e₂.hom.app (op ⦋0⦌) y₂ = v₂)
    (hfx : f.app (op ⦋0⦌) x₁ = x₂) (hfy : f.app (op ⦋0⦌) y₁ = y₂)
    (hgx : g.app (op ⦋0⦌) u₁ = u₂) (hgy : g.app (op ⦋0⦌) v₁ = v₂) :
    rightMappingSpaceMap f x₁ y₁ ≫ eqToHom (by rw [hfx, hfy]) ≫
        (rightMappingSpaceIsoOfIso e₂ hx₂ hy₂).hom =
      (rightMappingSpaceIsoOfIso e₁ hx₁ hy₁).hom ≫
        rightMappingSpaceMap g u₁ v₁ ≫ eqToHom (by rw [hgx, hgy]) := by
  subst hx₁; subst hy₁; subst hx₂; subst hy₂; subst hfx; subst hfy
  dsimp only [rightMappingSpaceIsoOfIso]
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rw [← rightMappingSpaceMap_comp, rightMappingSpaceMap_congr hfg, rightMappingSpaceMap_comp,
    Category.assoc]

private theorem joinMappingBridgeOpIso_inv_leftVertex :
    (joinMappingBridgeOpIso p q).inv.app (op ⦋0⦌)
        (joinMappingBridgeLeftVertex (SSet.opFunctor.map q) (SSet.opFunctor.map p)) =
      SSet.opObjEquiv.symm (joinMappingBridgeRightVertex p q) := by
  have h := joinMappingBridgeOpIso_hom_leftVertex p q
  rw [← h]
  exact ConcreteCategory.congr_hom
    (NatTrans.congr_app (joinMappingBridgeOpIso p q).hom_inv_id (op ⦋0⦌)) _

private theorem joinMappingBridgeOpIso_inv_rightVertex :
    (joinMappingBridgeOpIso p q).inv.app (op ⦋0⦌)
        (joinMappingBridgeRightVertex (SSet.opFunctor.map q) (SSet.opFunctor.map p)) =
      SSet.opObjEquiv.symm (joinMappingBridgeLeftVertex p q) := by
  have h := joinMappingBridgeOpIso_hom_rightVertex p q
  rw [← h]
  exact ConcreteCategory.congr_hom
    (NatTrans.congr_app (joinMappingBridgeOpIso p q).hom_inv_id (op ⦋0⦌)) _

/-- Strict natural isomorphism `N^op = (joinRightMapping p q).op ≅ Hom^R_{D^op}(y, x)`
(HTT Remark 4.1.1.6, printed p. 225). -/
def joinRightMappingOpIsoBridgeOpRightMapping :
    (joinRightMapping p q).op ≅
      rightMappingSpace (C := (joinMappingBridge p q).op)
        (SSet.opObjEquiv.symm (joinMappingBridgeRightVertex p q))
        (SSet.opObjEquiv.symm (joinMappingBridgeLeftVertex p q)) :=
  joinRightMappingOpIsoJoinLeftMappingOp p q ≪≫
    joinLeftMappingIsoBridgeRightMapping (SSet.opFunctor.map q) (SSet.opFunctor.map p) ≪≫
    rightMappingSpaceIsoOfIso (joinMappingBridgeOpIso p q).symm
      (joinMappingBridgeOpIso_inv_leftVertex p q)
      (joinMappingBridgeOpIso_inv_rightVertex p q)

/-- `joinRightMappingOpIsoBridgeOpRightMapping` is strictly natural in `(K, L, C, p, q)`. -/
theorem joinRightMappingOpIsoBridgeOpRightMapping_naturality
    (a : K' ⟶ K) (b : L' ⟶ L) (c : C ⟶ C')
    {p' : K' ⟶ C'} {q' : L' ⟶ C'} (hp : a ≫ p ≫ c = p') (hq : b ≫ q ≫ c = q') :
    SSet.opFunctor.map (joinRightMappingChange p q a b c hp hq) ≫
        (joinRightMappingOpIsoBridgeOpRightMapping p' q').hom =
      (joinRightMappingOpIsoBridgeOpRightMapping p q).hom ≫
        rightMappingSpaceMap (SSet.opFunctor.map (joinMappingBridgeMap p q a b c hp hq))
          (SSet.opObjEquiv.symm (joinMappingBridgeRightVertex p q))
          (SSet.opObjEquiv.symm (joinMappingBridgeLeftVertex p q)) ≫
        eqToHom (by
          change rightMappingSpace
              (SSet.opObjEquiv.symm ((joinMappingBridgeMap p q a b c hp hq).app (op ⦋0⦌)
                (joinMappingBridgeRightVertex p q)))
              (SSet.opObjEquiv.symm ((joinMappingBridgeMap p q a b c hp hq).app (op ⦋0⦌)
                (joinMappingBridgeLeftVertex p q))) = _
          rw [joinMappingBridgeMap_rightVertex, joinMappingBridgeMap_leftVertex]) := by
  have h1 := joinRightMappingOpIsoJoinLeftMappingOp_naturality p q a b c hp hq
  have h2 := joinLeftMappingIsoBridgeRightMapping_naturality
    (SSet.opFunctor.map q) (SSet.opFunctor.map p)
    (SSet.opFunctor.map b) (SSet.opFunctor.map a) (SSet.opFunctor.map c)
    (by rw [← Functor.map_comp, ← Functor.map_comp, hq])
    (by rw [← Functor.map_comp, ← Functor.map_comp, hp])
  have hinv_nat :
      joinMappingBridgeMap (SSet.opFunctor.map q) (SSet.opFunctor.map p)
          (SSet.opFunctor.map b) (SSet.opFunctor.map a) (SSet.opFunctor.map c)
          (by rw [← Functor.map_comp, ← Functor.map_comp, hq])
          (by rw [← Functor.map_comp, ← Functor.map_comp, hp]) ≫
        (joinMappingBridgeOpIso p' q').inv =
      (joinMappingBridgeOpIso p q).inv ≫
        SSet.opFunctor.map (joinMappingBridgeMap p q a b c hp hq) := by
    rw [Iso.comp_inv_eq, Category.assoc,
      joinMappingBridgeOpIso_naturality p q a b c hp hq, Iso.inv_hom_id_assoc]
  have hgx : (SSet.opFunctor.map (joinMappingBridgeMap p q a b c hp hq)).app (op ⦋0⦌)
      (SSet.opObjEquiv.symm (joinMappingBridgeRightVertex p q)) =
      SSet.opObjEquiv.symm (joinMappingBridgeRightVertex p' q') :=
    congrArg SSet.opObjEquiv.symm (joinMappingBridgeMap_rightVertex p q a b c hp hq)
  have hgy : (SSet.opFunctor.map (joinMappingBridgeMap p q a b c hp hq)).app (op ⦋0⦌)
      (SSet.opObjEquiv.symm (joinMappingBridgeLeftVertex p q)) =
      SSet.opObjEquiv.symm (joinMappingBridgeLeftVertex p' q') :=
    congrArg SSet.opObjEquiv.symm (joinMappingBridgeMap_leftVertex p q a b c hp hq)
  have h3 := rightMappingSpaceIsoOfIso_naturality
    (joinMappingBridgeOpIso p q).symm (joinMappingBridgeOpIso p' q').symm
    (joinMappingBridgeMap (SSet.opFunctor.map q) (SSet.opFunctor.map p)
      (SSet.opFunctor.map b) (SSet.opFunctor.map a) (SSet.opFunctor.map c)
      (by rw [← Functor.map_comp, ← Functor.map_comp, hq])
      (by rw [← Functor.map_comp, ← Functor.map_comp, hp]))
    (SSet.opFunctor.map (joinMappingBridgeMap p q a b c hp hq))
    hinv_nat
    (joinMappingBridgeOpIso_inv_leftVertex p q) (joinMappingBridgeOpIso_inv_rightVertex p q)
    (joinMappingBridgeOpIso_inv_leftVertex p' q') (joinMappingBridgeOpIso_inv_rightVertex p' q')
    (joinMappingBridgeMap_leftVertex (SSet.opFunctor.map q) (SSet.opFunctor.map p)
      (SSet.opFunctor.map b) (SSet.opFunctor.map a) (SSet.opFunctor.map c) _ _)
    (joinMappingBridgeMap_rightVertex (SSet.opFunctor.map q) (SSet.opFunctor.map p)
      (SSet.opFunctor.map b) (SSet.opFunctor.map a) (SSet.opFunctor.map c) _ _)
    hgx hgy
  dsimp only [joinRightMappingOpIsoBridgeOpRightMapping, Iso.trans_hom]
  rw [← Category.assoc, ← Category.assoc, h1, Category.assoc, Category.assoc,
    ← Category.assoc _ (joinLeftMappingIsoBridgeRightMapping _ _).hom,
    h2, Category.assoc, Category.assoc, h3]
  simp only [Category.assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem sharedRightMapping_fst_right {X : SSet.{u}} (x y : X _⦋0⦌)
    (d : SimplexCategoryᵒᵖ) (t : (LeanFormalizations.Quasicategories.rightMappingSpace x y).obj d) :
    ((pullback.fst (leftJoinExtensionsProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X))
        (SSet.const x)).app d t).right =
      (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv (SSet.stdSimplex.obj d.unop)
        x y (SSet.yonedaEquiv.symm t)).val := by
  let K : SSet.{u} := Δ[0]
  let p : Under K := Under.mk (SSet.const y)
  let e := (simplicialJoinUnderRightAdjunction K).homEquiv (SSet.stdSimplex.obj d.unop) p
  let f : SSet.stdSimplex.obj d.unop ⟶ pullback (leftJoinExtensionsProjection p.hom) (SSet.const x : K ⟶ X) :=
    SSet.yonedaEquiv.symm t
  let g : SSet.stdSimplex.obj d.unop ⟶ (leftJoinExtensionsArrow K ⋙ Arrow.leftFunc).obj p :=
    f ≫ pullback.fst (leftJoinExtensionsProjection p.hom) (SSet.const x : K ⟶ X)
  let a := e.symm g
  have he := simplicialJoinUnderRight_homEquiv_app_right a d
    (SSet.yonedaEquiv (𝟙 (SSet.stdSimplex.obj d.unop)))
  rw [show e a = g from e.apply_symm_apply g] at he
  have hv : g.app d (SSet.yonedaEquiv (𝟙 (SSet.stdSimplex.obj d.unop))) = SSet.yonedaEquiv g := by
    have h := SSet.yonedaEquiv_comp (𝟙 (SSet.stdSimplex.obj d.unop)) g
    rw [Category.id_comp] at h
    exact h.symm
  rw [hv, Equiv.symm_apply_apply] at he
  have hg : SSet.yonedaEquiv g =
      (pullback.fst (leftJoinExtensionsProjection p.hom) (SSet.const x : K ⟶ X)).app d t := by
    dsimp only [g]
    rw [SSet.yonedaEquiv_comp]
    exact congrArg _ (Equiv.apply_symm_apply SSet.yonedaEquiv t)
  rw [hg] at he
  change ((pullback.fst (leftJoinExtensionsProjection p.hom) (SSet.const x)).app d t).right = a.right
  exact he.trans ((congrArg (fun h ↦ h ≫ a.right)
    (simplicialJoinBifunctor.map_id ((SSet.stdSimplex.obj d.unop), K))).trans (Category.id_comp _))

set_option backward.isDefEq.respectTransparency false in
private theorem leftMapping_fst_right {X : SSet.{u}} (x y : X _⦋0⦌)
    (d : SimplexCategoryᵒᵖ) (s : (leftMappingSpace x y).obj d) :
    ((pullback.fst (joinExtensionsProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X))
        (SSet.const y)).app d s).right =
      (leftMappingSpaceHomEquiv (SSet.stdSimplex.obj d.unop) x y (SSet.yonedaEquiv.symm s)).val := by
  rcases d with ⟨⟨n⟩⟩
  have h := leftMappingSpaceHomEquiv_standard_val x y n (SSet.yonedaEquiv.symm s)
  have hcomp : SSet.yonedaEquiv
      ((SSet.yonedaEquiv.symm s : (Δ[n] : SSet.{u}) ⟶
        pullback (joinExtensionsProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)) (SSet.const y)) ≫
        pullback.fst (joinExtensionsProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X))
          (SSet.const y)) =
      (pullback.fst (joinExtensionsProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X))
        (SSet.const y)).app (op ⦋n⦌) s := by
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  erw [hcomp] at h
  exact h.symm

set_option backward.isDefEq.respectTransparency false in
private theorem leftMappingSpaceOpIso_naturality {X Y : SSet.{u}} (f : X ⟶ Y) (x y : X _⦋0⦌) :
    SSet.opFunctor.map (leftMappingSpaceMap f x y) ≫
        (leftMappingSpaceOpIso (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)).hom =
      (leftMappingSpaceOpIso x y).hom ≫
        LeanFormalizations.Quasicategories.rightMappingSpaceMap (SSet.opFunctor.map f)
          (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x) := by
  let x' := f.app (op ⦋0⦌) x
  let y' := f.app (op ⦋0⦌) y
  let ax : X.op _⦋0⦌ := SSet.opObjEquiv.symm y
  let bx : X.op _⦋0⦌ := SSet.opObjEquiv.symm x
  let ay : Y.op _⦋0⦌ := SSet.opObjEquiv.symm y'
  let by_ : Y.op _⦋0⦌ := SSet.opObjEquiv.symm x'
  apply pullback.hom_ext
  · apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro s
    apply Under.UnderMorphism.ext
    have hL : (((SSet.opFunctor.map (leftMappingSpaceMap f x y) ≫
        (leftMappingSpaceOpIso x' y').hom) ≫
        pullback.fst (leftJoinExtensionsProjection (SSet.const by_)) (SSet.const ay)).app d s).right =
        simplicialJoinBifunctor.map
          (𝟙 (SSet.stdSimplex.obj d.unop) ×ₘ (SSet.stdSimplex.opIso ⦋0⦌).inv) ≫
        (oppositeUnderJoinSimplexIso Δ[0] d.unop).inv ≫
        SSet.opFunctor.map ((leftMappingSpaceHomEquiv (SSet.stdSimplex.obj d.unop) x y
          (SSet.yonedaEquiv.symm (SSet.opObjEquiv s))).val ≫ f) := by
      have hfst : (SSet.opFunctor.map (leftMappingSpaceMap f x y) ≫
          (leftMappingSpaceOpIso x' y').hom) ≫
          pullback.fst (leftJoinExtensionsProjection (SSet.const by_)) (SSet.const ay) =
          SSet.opFunctor.map (leftMappingSpaceMap f x y ≫
            pullback.fst (joinExtensionsProjection (SSet.const x')) (SSet.const y')) ≫
            (oppositePointUndercategoryIso x').hom := by
        rw [Category.assoc, leftMappingSpaceOpIso_hom_fst, ← Category.assoc, ← Functor.map_comp]
      rw [hfst]
      change ((oppositePointUndercategoryIso x').hom.app d
        ((SSet.opFunctor.map (leftMappingSpaceMap f x y ≫
          pullback.fst (joinExtensionsProjection (SSet.const x')) (SSet.const y'))).app d s)).right = _
      rw [oppositePointUndercategoryIso_app_right]
      congr 2
      apply congrArg SSet.opFunctor.map
      have hev : (SSet.opObjEquiv ((SSet.opFunctor.map (leftMappingSpaceMap f x y ≫
          pullback.fst (joinExtensionsProjection (SSet.const x')) (SSet.const y'))).app d s)).right =
          (leftMappingSpaceHomEquiv (SSet.stdSimplex.obj d.unop) x' y'
            (SSet.yonedaEquiv.symm (SSet.opObjEquiv s) ≫ leftMappingSpaceMap f x y)).val := by
        have hcomp : SSet.yonedaEquiv.symm ((leftMappingSpaceMap f x y).app d (SSet.opObjEquiv s)) =
            SSet.yonedaEquiv.symm (SSet.opObjEquiv s) ≫ leftMappingSpaceMap f x y := by
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        rw [← hcomp]
        exact leftMapping_fst_right x' y' d ((leftMappingSpaceMap f x y).app d (SSet.opObjEquiv s))
      rw [hev, leftMappingSpaceMap_homEquiv]
    have hR : ((((leftMappingSpaceOpIso x y).hom ≫
        LeanFormalizations.Quasicategories.rightMappingSpaceMap (SSet.opFunctor.map f) ax bx) ≫
        pullback.fst (leftJoinExtensionsProjection (SSet.const by_)) (SSet.const ay)).app d s).right =
        simplicialJoinBifunctor.map
          (𝟙 (SSet.stdSimplex.obj d.unop) ×ₘ (SSet.stdSimplex.opIso ⦋0⦌).inv) ≫
        (oppositeUnderJoinSimplexIso Δ[0] d.unop).inv ≫
        SSet.opFunctor.map (leftMappingSpaceHomEquiv (SSet.stdSimplex.obj d.unop) x y
          (SSet.yonedaEquiv.symm (SSet.opObjEquiv s))).val ≫ SSet.opFunctor.map f := by
      let t : (LeanFormalizations.Quasicategories.rightMappingSpace ax bx).obj d :=
        (leftMappingSpaceOpIso x y).hom.app d s
      let rm := LeanFormalizations.Quasicategories.rightMappingSpaceMap (SSet.opFunctor.map f) ax bx
      have h1 : (((leftMappingSpaceOpIso x y).hom ≫ rm ≫
          pullback.fst (leftJoinExtensionsProjection (SSet.const by_)) (SSet.const ay)).app d s).right =
          (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv
            (SSet.stdSimplex.obj d.unop) ay by_ (SSet.yonedaEquiv.symm t ≫ rm)).val := by
        have hcomp : SSet.yonedaEquiv.symm (rm.app d t) = SSet.yonedaEquiv.symm t ≫ rm := by
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        rw [← hcomp]
        exact sharedRightMapping_fst_right ay by_ d (rm.app d t)
      have hrm := LeanFormalizations.Quasicategories.rightMappingSpaceMap_homEquiv
        (SSet.opFunctor.map f) ax bx (SSet.yonedaEquiv.symm t)
      have h2 : (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv
          (SSet.stdSimplex.obj d.unop) ax bx (SSet.yonedaEquiv.symm t)).val =
          (((leftMappingSpaceOpIso x y).hom ≫
            pullback.fst (leftJoinExtensionsProjection (SSet.const bx)) (SSet.const ax)).app d s).right :=
        (sharedRightMapping_fst_right ax bx d t).symm
      rw [Category.assoc (leftMappingSpaceOpIso x y).hom, h1]
      erw [hrm]
      rw [h2, leftMappingSpaceOpIso_hom_fst]
      change ((oppositePointUndercategoryIso x).hom.app d
        ((SSet.opFunctor.map (pullback.fst (joinExtensionsProjection (SSet.const x))
          (SSet.const y))).app d s)).right ≫ SSet.opFunctor.map f = _
      rw [oppositePointUndercategoryIso_app_right, Category.assoc, Category.assoc]
      congr 2
      exact congrArg (· ≫ SSet.opFunctor.map f)
        (congrArg SSet.opFunctor.map (leftMapping_fst_right x y d (SSet.opObjEquiv s)))
    rw [hL, hR, Functor.map_comp]
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

set_option backward.isDefEq.respectTransparency false in
/-- `leftMappingSpaceIsoOpRightMappingSpace` is strictly natural in ambient maps. -/
theorem leftMappingSpaceIsoOpRightMappingSpace_naturality {X Y : SSet.{u}}
    (f : X ⟶ Y) (x y : X _⦋0⦌) :
    leftMappingSpaceMap f x y ≫
        (leftMappingSpaceIsoOpRightMappingSpace (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)).hom =
      (leftMappingSpaceIsoOpRightMappingSpace x y).hom ≫
        SSet.opFunctor.map (rightMappingSpaceMap (SSet.opFunctor.map f)
          (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x)) := by
  dsimp only [leftMappingSpaceIsoOpRightMappingSpace, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom]
  rw [← Category.assoc]
  have hinv : leftMappingSpaceMap f x y ≫
      (SSet.opFunctorCompOpFunctorIso.app
        (leftMappingSpace (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y))).inv =
      (SSet.opFunctorCompOpFunctorIso.app (leftMappingSpace x y)).inv ≫
        SSet.opFunctor.map (SSet.opFunctor.map (leftMappingSpaceMap f x y)) :=
    opFunctorCompOpFunctorIso_inv_nat (leftMappingSpaceMap f x y)
  rw [hinv, Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
  congr 1
  apply congrArg SSet.opFunctor.map
  simp only [Category.assoc]
  rw [← Category.assoc _ (leftMappingSpaceOpIso _ _).hom, leftMappingSpaceOpIso_naturality,
    Category.assoc]
  apply congrArg ((leftMappingSpaceOpIso x y).hom ≫ ·)
  apply (cancel_mono (rightMappingSpaceIso
    (SSet.opObjEquiv.symm (f.app (op ⦋0⦌) y)) (SSet.opObjEquiv.symm (f.app (op ⦋0⦌) x))).hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc]
  have hrnat := rightMappingSpaceIso_naturality (SSet.opFunctor.map f)
    (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x)
  erw [hrnat]
  rw [Iso.inv_hom_id_assoc]

/-- Strict natural isomorphism `N = joinRightMapping p q ≅ Hom^L_D(x, y)` (HTT Remark 4.1.1.6,
printed p. 225). -/
def joinRightMappingIsoBridgeLeftMapping :
    joinRightMapping p q ≅
      leftMappingSpace (joinMappingBridgeLeftVertex p q) (joinMappingBridgeRightVertex p q) :=
  (SSet.opFunctorCompOpFunctorIso.app (joinRightMapping p q)).symm ≪≫
    SSet.opFunctor.mapIso (joinRightMappingOpIsoBridgeOpRightMapping p q) ≪≫
    (leftMappingSpaceIsoOpRightMappingSpace
      (joinMappingBridgeLeftVertex p q) (joinMappingBridgeRightVertex p q)).symm

private theorem leftMappingSpaceIsoOpRightMappingSpace_eqToHom {X : SSet.{u}}
    {x x' y y' : X _⦋0⦌} (hx : x = x') (hy : y = y') :
    eqToHom (by rw [hx, hy]) ≫ (leftMappingSpaceIsoOpRightMappingSpace x' y').hom =
      (leftMappingSpaceIsoOpRightMappingSpace x y).hom ≫
        SSet.opFunctor.map (eqToHom (by rw [hy, hx])) := by
  subst hx; subst hy; simp

set_option backward.isDefEq.respectTransparency false in
/-- `joinRightMappingIsoBridgeLeftMapping` is strictly natural in `(K, L, C, p, q)`. -/
theorem joinRightMappingIsoBridgeLeftMapping_naturality
    (a : K' ⟶ K) (b : L' ⟶ L) (c : C ⟶ C')
    {p' : K' ⟶ C'} {q' : L' ⟶ C'} (hp : a ≫ p ≫ c = p') (hq : b ≫ q ≫ c = q') :
    joinRightMappingChange p q a b c hp hq ≫ (joinRightMappingIsoBridgeLeftMapping p' q').hom =
      (joinRightMappingIsoBridgeLeftMapping p q).hom ≫
        leftMappingSpaceMap (joinMappingBridgeMap p q a b c hp hq)
          (joinMappingBridgeLeftVertex p q) (joinMappingBridgeRightVertex p q) ≫
        eqToHom (by rw [joinMappingBridgeMap_leftVertex, joinMappingBridgeMap_rightVertex]) := by
  let f := joinMappingBridgeMap p q a b c hp hq
  let x := joinMappingBridgeLeftVertex p q
  let y := joinMappingBridgeRightVertex p q
  let x' := joinMappingBridgeLeftVertex p' q'
  let y' := joinMappingBridgeRightVertex p' q'
  have hx : f.app (op ⦋0⦌) x = x' := joinMappingBridgeMap_leftVertex p q a b c hp hq
  have hy : f.app (op ⦋0⦌) y = y' := joinMappingBridgeMap_rightVertex p q a b c hp hq
  apply (cancel_mono (leftMappingSpaceIsoOpRightMappingSpace x' y').hom).1
  simp only [joinRightMappingIsoBridgeLeftMapping, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Category.assoc]
  rw [Iso.inv_hom_id, Category.comp_id]
  have hinv : joinRightMappingChange p q a b c hp hq ≫
      (SSet.opFunctorCompOpFunctorIso.app (joinRightMapping p' q')).inv =
      (SSet.opFunctorCompOpFunctorIso.app (joinRightMapping p q)).inv ≫
        SSet.opFunctor.map (SSet.opFunctor.map (joinRightMappingChange p q a b c hp hq)) :=
    opFunctorCompOpFunctorIso_inv_nat (joinRightMappingChange p q a b c hp hq)
  have hfx : (SSet.opFunctor.map f).app (op ⦋0⦌) (SSet.opObjEquiv.symm x) = SSet.opObjEquiv.symm x' :=
    congrArg SSet.opObjEquiv.symm hx
  have hfy : (SSet.opFunctor.map f).app (op ⦋0⦌) (SSet.opObjEquiv.symm y) = SSet.opObjEquiv.symm y' :=
    congrArg SSet.opObjEquiv.symm hy
  have hL : joinRightMappingChange p q a b c hp hq ≫
      (SSet.opFunctorCompOpFunctorIso.app (joinRightMapping p' q')).inv ≫
        SSet.opFunctor.map (joinRightMappingOpIsoBridgeOpRightMapping p' q').hom =
      (SSet.opFunctorCompOpFunctorIso.app (joinRightMapping p q)).inv ≫
        SSet.opFunctor.map (joinRightMappingOpIsoBridgeOpRightMapping p q).hom ≫
        SSet.opFunctor.map (rightMappingSpaceMap (SSet.opFunctor.map f)
          (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x)) ≫
        SSet.opFunctor.map (eqToHom (by rw [hfy, hfx])) := by
    rw [← Category.assoc, hinv, Category.assoc, ← Functor.map_comp,
      joinRightMappingOpIsoBridgeOpRightMapping_naturality p q a b c hp hq]
    simp only [Functor.map_comp, f, x, y]
  have hR : (leftMappingSpaceIsoOpRightMappingSpace x y).inv ≫
      leftMappingSpaceMap f x y ≫
        eqToHom (by rw [hx, hy]) ≫
        (leftMappingSpaceIsoOpRightMappingSpace x' y').hom =
      SSet.opFunctor.map (rightMappingSpaceMap (SSet.opFunctor.map f)
          (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x)) ≫
        SSet.opFunctor.map (eqToHom (by rw [hfy, hfx])) := by
    rw [leftMappingSpaceIsoOpRightMappingSpace_eqToHom hx hy,
      ← Category.assoc (leftMappingSpaceMap f x y),
      leftMappingSpaceIsoOpRightMappingSpace_naturality f x y,
      ← Category.assoc (leftMappingSpaceIsoOpRightMappingSpace x y).inv,
      ← Category.assoc (leftMappingSpaceIsoOpRightMappingSpace x y).inv,
      Iso.inv_hom_id, Category.id_comp]
  rw [hL, ← hR]

end RightMappingIdentification

section QuasicategoryBridge

variable {K L C : SSet.{u}} (p : K ⟶ C) (q : L ⟶ C)

private theorem mono_whiskerLeft_sset (A : SSet.{u}) {X Y : SSet.{u}} (f : X ⟶ Y) [Mono f] :
    Mono (A ◁ f) := by
  apply (NatTrans.mono_iff_mono_app _).2
  intro d
  rw [mono_iff_injective]
  rintro ⟨a₁, x₁⟩ ⟨a₂, x₂⟩ h
  have h1 : a₁ = a₂ := congrArg Prod.fst h
  have h2 : f.app d x₁ = f.app d x₂ := congrArg Prod.snd h
  exact Prod.ext h1
    ((mono_iff_injective (f.app d)).1 ((NatTrans.mono_iff_mono_app f).1 inferInstance d) h2)

private theorem epi_whiskerLeft_sset (A : SSet.{u}) {X Y : SSet.{u}} (f : X ⟶ Y) [Epi f] :
    Epi (A ◁ f) := by
  apply (NatTrans.epi_iff_epi_app _).2
  intro d
  rw [epi_iff_surjective]
  rintro ⟨a, y⟩
  obtain ⟨x, hx⟩ := (epi_iff_surjective (f.app d)).1
    ((NatTrans.epi_iff_epi_app f).1 inferInstance d) y
  exact ⟨(a, x), Prod.ext rfl hx⟩

private theorem horn_vertex_mem {n : ℕ} {i : Fin (n + 3)} (h0 : 0 < i) (hn : i < Fin.last (n + 2))
    (j : Fin (n + 3)) :
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ j) ∈
      (Λ[n + 2, i] : SSet.Subcomplex (Δ[n + 2] : SSet.{u})).obj (op ⦋0⦌) := by
  rw [SSet.mem_horn_iff_notMem_range]
  by_cases hj0 : j = 0
  · refine ⟨Fin.last (n + 2), ne_of_gt hn, ?_⟩
    rintro ⟨k, hk⟩
    change j = Fin.last (n + 2) at hk
    rw [hj0] at hk
    exact (by omega : (0 : ℕ) ≠ n + 2) (congrArg Fin.val hk)
  · refine ⟨0, ne_of_lt h0, ?_⟩
    rintro ⟨k, hk⟩
    change j = 0 at hk
    exact hj0 hk

private def adjEdgeHom {n : ℕ} (j : Fin (n + 2)) : ⦋1⦌ ⟶ ⦋n + 2⦌ :=
  SimplexCategory.Hom.mk ⟨fun t ↦ if t = 0 then j.castSucc else j.succ, by
    intro a b hab
    fin_cases a <;> fin_cases b
    · exact le_rfl
    · exact Fin.castSucc_le_succ j
    · exact absurd hab (by decide)
    · exact le_rfl⟩

private theorem horn_adj_edge_mem {n : ℕ} {i : Fin (n + 3)}
    (h0 : 0 < i) (hn : i < Fin.last (n + 2)) (j : Fin (n + 2)) :
    SSet.stdSimplex.objEquiv.symm (adjEdgeHom j) ∈
      (Λ[n + 2, i] : SSet.Subcomplex (Δ[n + 2] : SSet.{u})).obj (op ⦋1⦌) := by
  rw [SSet.mem_horn_iff_notMem_range]
  by_cases h1 : j.val = 0
  · refine ⟨Fin.last (n + 2), ne_of_gt hn, ?_⟩
    rintro ⟨t, ht⟩
    change (if t = 0 then j.castSucc else j.succ) = Fin.last (n + 2) at ht
    fin_cases t
    · have := congrArg Fin.val ht
      change j.val = n + 2 at this; omega
    · have := congrArg Fin.val ht
      change j.val + 1 = n + 2 at this; omega
  · refine ⟨0, ne_of_lt h0, ?_⟩
    rintro ⟨t, ht⟩
    change (if t = 0 then j.castSucc else j.succ) = 0 at ht
    fin_cases t
    · have := congrArg Fin.val ht
      change j.val = 0 at this; omega
    · have := congrArg Fin.val ht
      change j.val + 1 = 0 at this; omega

private theorem horn_cut_exists {n : ℕ} {i : Fin (n + 3)}
    (h0 : 0 < i) (hn : i < Fin.last (n + 2))
    (g : (Λ[n + 2, i] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) :
    ∃ cut : ⦋n + 2⦌ ⟶ ⦋1⦌,
      Λ[n + 2, i].ι ≫ SSet.stdSimplex.map cut = g := by
  let v : Fin (n + 3) → Fin 2 := fun j ↦
    (SSet.stdSimplex.objEquiv (g.app (op ⦋0⦌)
      ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ j),
        horn_vertex_mem h0 hn j⟩)).toOrderHom 0
  have hv_adj : ∀ j : Fin (n + 2), v j.castSucc ≤ v j.succ := by
    intro j
    let edge : (Λ[n + 2, i] : SSet.{u}) _⦋1⦌ :=
      ⟨SSet.stdSimplex.objEquiv.symm (adjEdgeHom j), horn_adj_edge_mem h0 hn j⟩
    let fe : ⦋1⦌ ⟶ ⦋1⦌ := SSet.stdSimplex.objEquiv (g.app (op ⦋1⦌) edge)
    have h0' : fe.toOrderHom 0 = v j.castSucc := by
      have hnat : g.app (op ⦋0⦌) ((Λ[n + 2, i] : SSet.{u}).map
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op edge) =
          (Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op (g.app (op ⦋1⦌) edge) :=
        g.naturality_apply (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op edge
      have he0 : (Λ[n + 2, i] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op edge =
          ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ j.castSucc),
            horn_vertex_mem h0 hn j.castSucc⟩ := by
        apply Subtype.ext
        apply SSet.stdSimplex.objEquiv.injective
        ext t; fin_cases t; rfl
      rw [he0] at hnat
      exact congrArg (fun x ↦ (SSet.stdSimplex.objEquiv x).toOrderHom 0) hnat.symm
    have h1' : fe.toOrderHom 1 = v j.succ := by
      have hnat : g.app (op ⦋0⦌) ((Λ[n + 2, i] : SSet.{u}).map
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op edge) =
          (Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op (g.app (op ⦋1⦌) edge) :=
        g.naturality_apply (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op edge
      have he1 : (Λ[n + 2, i] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op edge =
          ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ j.succ),
            horn_vertex_mem h0 hn j.succ⟩ := by
        apply Subtype.ext
        apply SSet.stdSimplex.objEquiv.injective
        ext t; fin_cases t; rfl
      rw [he1] at hnat
      exact congrArg (fun x ↦ (SSet.stdSimplex.objEquiv x).toOrderHom 0) hnat.symm
    rw [← h0', ← h1']
    exact fe.toOrderHom.monotone (by decide : (0 : Fin 2) ≤ 1)
  let cut : ⦋n + 2⦌ ⟶ ⦋1⦌ :=
    SimplexCategory.Hom.mk ⟨v, Fin.monotone_iff_le_succ.2 hv_adj⟩
  refine ⟨cut, ?_⟩
  apply SSet.hom_ext
  rintro ⟨d⟩
  apply ConcreteCategory.hom_ext
  intro s
  apply SSet.stdSimplex.objEquiv.injective
  ext t
  have hnat : g.app (op ⦋0⦌) ((Λ[n + 2, i] : SSet.{u}).map
      (SimplexCategory.const ⦋0⦌ d t).op s) =
      (Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ d t).op (g.app (op d) s) :=
    g.naturality_apply (SimplexCategory.const ⦋0⦌ d t).op s
  have hs0 : (Λ[n + 2, i] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ d t).op s =
      ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌
        ((SSet.stdSimplex.objEquiv s.val).toOrderHom t)),
        horn_vertex_mem h0 hn _⟩ := by
    apply Subtype.ext
    apply SSet.stdSimplex.objEquiv.injective
    ext k; fin_cases k; rfl
  rw [hs0] at hnat
  have ht := congrArg (fun x ↦ (SSet.stdSimplex.objEquiv x).toOrderHom 0) hnat
  exact congrArg Fin.val ht

private theorem joinMappingBridge_horn_cut_eq {n : ℕ} {i : Fin (n + 3)}
    (f : (Λ[n + 2, i] : SSet.{u}) ⟶ joinMappingBridge p q)
    (cut : ⦋n + 2⦌ ⟶ ⦋1⦌)
    (hcut : Λ[n + 2, i].ι ≫ SSet.stdSimplex.map cut = f ≫ joinMappingBridgeProjection p q)
    {d : SimplexCategory} (s : (Λ[n + 2, i] : SSet.{u}).obj (op d)) :
    (f.app (op d) s).cut = SSet.stdSimplex.objEquiv s.val ≫ cut := by
  have h := congrArg (fun m ↦ SSet.stdSimplex.objEquiv (m.app (op d) s)) hcut.symm
  dsimp only [NatTrans.comp_app, types_comp_apply, joinMappingBridgeProjection] at h
  exact (Equiv.apply_symm_apply SSet.stdSimplex.objEquiv.{u} _).symm.trans h

private theorem surjectiveCutSplit {n : ℕ} (cut : ⦋n + 2⦌ ⟶ ⦋1⦌)
    (h0 : cut.toOrderHom 0 = 0) (h1 : cut.toOrderHom (Fin.last (n + 2)) = 1) :
    ∃ (a b : ℕ), a + b + 1 = n + 2 ∧
      ∀ j : Fin (n + 3), cut.toOrderHom j = 0 ↔ j.val ≤ a := by
  let S : Finset (Fin (n + 3)) := Finset.univ.filter fun j ↦ cut.toOrderHom j = 0
  have hSne : S.Nonempty := ⟨0, Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩⟩
  let m : Fin (n + 3) := S.max' hSne
  have hm0 : cut.toOrderHom m = 0 := (Finset.mem_filter.1 (Finset.max'_mem S hSne)).2
  have hmlt : m.val < n + 2 := by
    by_contra hge
    have hmeq : m = Fin.last (n + 2) := Fin.ext (by have := m.isLt; change m.val = n + 2; omega)
    rw [hmeq] at hm0
    exact (by decide : (1 : Fin 2) ≠ 0) (h1.symm.trans hm0)
  refine ⟨m.val, n + 1 - m.val, by omega, fun j ↦ ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩⟩
  · exact Finset.le_max' S j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩)
  · exact le_antisymm (hm0 ▸ cut.toOrderHom.monotone hj) (Fin.zero_le _)

private def cutLeftInclusion {n a : ℕ} (ha : a ≤ n) : ⦋a⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.Hom.mk ⟨fun j ↦ ⟨j.val, by
    have hj : j.val < a + 1 := j.isLt
    change j.val < n + 1; omega⟩, fun _ _ h ↦ h⟩

private def cutRightInclusion {n a b : ℕ} (hab : a + b + 1 = n) : ⦋b⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.Hom.mk ⟨fun j ↦ ⟨a + 1 + j.val, by
    have hj : j.val < b + 1 := j.isLt
    change a + 1 + j.val < n + 1; omega⟩, fun _ _ h ↦ by
      change a + 1 + _ ≤ a + 1 + _
      exact Nat.add_le_add_left h _⟩

private theorem fin2_eq_one_of_ne_zero {x : Fin 2} (h : x ≠ 0) : x = 1 := by
  match x with
  | ⟨0, _⟩ => exact absurd rfl h
  | ⟨1, _⟩ => rfl

private theorem fin2_eq_zero_of_ne_one {x : Fin 2} (h : x ≠ 1) : x = 0 := by
  match x with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => exact absurd rfl h

private def surjectiveCutLeftFiberIso {n a : ℕ} (cut : ⦋n⦌ ⟶ ⦋1⦌) (ha : a ≤ n)
    (hcut : ∀ j : Fin (n + 1), cut.toOrderHom j = 0 ↔ j.val ≤ a) :
    (Δ[a] : SSet.{u}) ≅ (cutLeftFiber.{u} cut : SSet.{u}) where
  hom :=
    { app := fun d ↦ ↾fun α ↦
        ⟨(SSet.stdSimplex.map (cutLeftInclusion ha)).app d α, fun t ↦
          (hcut _).2 (Nat.le_of_lt_succ ((SSet.stdSimplex.objEquiv α).toOrderHom t).isLt)⟩
      naturality := fun _ _ _ ↦ by
        apply ConcreteCategory.hom_ext; intro α; apply Subtype.ext
        exact ConcreteCategory.congr_hom ((SSet.stdSimplex.map (cutLeftInclusion ha)).naturality _) α }
  inv :=
    { app := fun d ↦ ↾fun ⟨β, hβ⟩ ↦
        SSet.stdSimplex.objEquiv.symm <|
          SimplexCategory.Hom.mk
            ⟨fun t ↦ ⟨((SSet.stdSimplex.objEquiv β).toOrderHom t).val,
                Nat.lt_succ_of_le ((hcut _).1 (hβ t))⟩,
             fun _ _ h ↦ (SSet.stdSimplex.objEquiv β).toOrderHom.monotone h⟩
      naturality := fun _ _ _ ↦ by
        apply ConcreteCategory.hom_ext; rintro ⟨β, hβ⟩
        apply SSet.stdSimplex.objEquiv.injective; ext t; rfl }
  hom_inv_id := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro α
    apply SSet.stdSimplex.objEquiv.injective; ext t; rfl
  inv_hom_id := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨β, hβ⟩
    apply Subtype.ext; apply SSet.stdSimplex.objEquiv.injective; ext t; rfl

private def surjectiveCutRightFiberIso {n a b : ℕ} (cut : ⦋n⦌ ⟶ ⦋1⦌) (hab : a + b + 1 = n)
    (hcut : ∀ j : Fin (n + 1), cut.toOrderHom j = 0 ↔ j.val ≤ a) :
    (Δ[b] : SSet.{u}) ≅ (cutRightFiber.{u} cut : SSet.{u}) where
  hom :=
    { app := fun d ↦ ↾fun α ↦
        ⟨(SSet.stdSimplex.map (cutRightInclusion hab)).app d α, fun t ↦
          fin2_eq_one_of_ne_zero fun h0 ↦ by
            have hle := (hcut _).1 h0
            change a + 1 + ((SSet.stdSimplex.objEquiv α).toOrderHom t).val ≤ a at hle
            omega⟩
      naturality := fun _ _ _ ↦ by
        apply ConcreteCategory.hom_ext; intro α; apply Subtype.ext
        exact ConcreteCategory.congr_hom
          ((SSet.stdSimplex.map (cutRightInclusion hab)).naturality _) α }
  inv :=
    { app := fun d ↦ ↾fun ⟨β, hβ⟩ ↦
        SSet.stdSimplex.objEquiv.symm <|
          SimplexCategory.Hom.mk
            ⟨fun t ↦ ⟨((SSet.stdSimplex.objEquiv β).toOrderHom t).val - (a + 1), by
                have hgt : a < ((SSet.stdSimplex.objEquiv β).toOrderHom t).val := by
                  by_contra hle
                  have h0 := (hcut _).2 (Nat.le_of_not_lt hle)
                  exact (by decide : (1 : Fin 2) ≠ 0) ((hβ t).symm.trans h0)
                have hlt : ((SSet.stdSimplex.objEquiv β).toOrderHom t).val < n + 1 :=
                  ((SSet.stdSimplex.objEquiv β).toOrderHom t).isLt
                change _ < b + 1
                omega⟩,
             fun _ _ h ↦ Nat.sub_le_sub_right
                ((SSet.stdSimplex.objEquiv β).toOrderHom.monotone h) (a + 1)⟩
      naturality := fun _ _ _ ↦ by
        apply ConcreteCategory.hom_ext; rintro ⟨β, hβ⟩
        apply SSet.stdSimplex.objEquiv.injective; ext t; rfl }
  hom_inv_id := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro α
    apply SSet.stdSimplex.objEquiv.injective; ext t
    change (a + 1 + ((SSet.stdSimplex.objEquiv α).toOrderHom t).val) - (a + 1) =
      ((SSet.stdSimplex.objEquiv α).toOrderHom t).val
    omega
  inv_hom_id := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨β, hβ⟩
    apply Subtype.ext; apply SSet.stdSimplex.objEquiv.injective; ext t
    have hgt : a < ((SSet.stdSimplex.objEquiv β).toOrderHom t).val := by
      by_contra hle
      have h0 := (hcut _).2 (Nat.le_of_not_lt hle)
      exact (by decide : (1 : Fin 2) ≠ 0) ((hβ t).symm.trans h0)
    change a + 1 + (((SSet.stdSimplex.objEquiv β).toOrderHom t).val - (a + 1)) =
      ((SSet.stdSimplex.objEquiv β).toOrderHom t).val
    omega

private theorem cutLeftFiberMap_mono {m n : SimplexCategory} (f : m ⟶ n)
    (hf : Function.Injective f.toOrderHom) (cut : n ⟶ ⦋1⦌) :
    Mono (cutLeftFiberMap.{u} f cut) := by
  apply (NatTrans.mono_iff_mono_app _).2
  intro d
  rw [mono_iff_injective]
  rintro ⟨α₁, h₁⟩ ⟨α₂, h₂⟩ h
  apply Subtype.ext
  apply SSet.stdSimplex.objEquiv.injective
  ext t
  have hval : f.toOrderHom ((SSet.stdSimplex.objEquiv α₁).toOrderHom t) =
      f.toOrderHom ((SSet.stdSimplex.objEquiv α₂).toOrderHom t) :=
    congrArg (fun x : (cutLeftFiber.{u} cut : SSet.{u}).obj d ↦
      (SSet.stdSimplex.objEquiv x.val).toOrderHom t) h
  exact congrArg Fin.val (hf hval)

private theorem cutRightFiberMap_mono {m n : SimplexCategory} (f : m ⟶ n)
    (hf : Function.Injective f.toOrderHom) (cut : n ⟶ ⦋1⦌) :
    Mono (cutRightFiberMap.{u} f cut) := by
  apply (NatTrans.mono_iff_mono_app _).2
  intro d
  rw [mono_iff_injective]
  rintro ⟨α₁, h₁⟩ ⟨α₂, h₂⟩ h
  apply Subtype.ext
  apply SSet.stdSimplex.objEquiv.injective
  ext t
  have hval : f.toOrderHom ((SSet.stdSimplex.objEquiv α₁).toOrderHom t) =
      f.toOrderHom ((SSet.stdSimplex.objEquiv α₂).toOrderHom t) :=
    congrArg (fun x : (cutRightFiber.{u} cut : SSet.{u}).obj d ↦
      (SSet.stdSimplex.objEquiv x.val).toOrderHom t) h
  exact congrArg Fin.val (hf hval)

private theorem cutJoinDomainMap_mono (K L : SSet.{u}) {m n : SimplexCategory} (f : m ⟶ n)
    (hf : Function.Injective f.toOrderHom) (cut : n ⟶ ⦋1⦌) :
    Mono (cutJoinDomainMap K L f cut) := by
  have : Mono (cutLeftFiberMap.{u} f cut) := cutLeftFiberMap_mono f hf cut
  have : Mono (cutRightFiberMap.{u} f cut) := cutRightFiberMap_mono f hf cut
  have : Mono (K ◁ cutLeftFiberMap.{u} f cut) := mono_whiskerLeft_sset K _
  have : Mono (L ◁ cutRightFiberMap.{u} f cut) := mono_whiskerLeft_sset L _
  exact simplicialJoin_map_mono (K ◁ cutLeftFiberMap.{u} f cut) (L ◁ cutRightFiberMap.{u} f cut)

private def finPredSkip {n : ℕ} (u : Fin (n + 2)) (x : Fin (n + 2)) (hx : x ≠ u) : Fin (n + 1) :=
  if h : x.val < u.val then ⟨x.val, by have := u.isLt; omega⟩
  else ⟨x.val - 1, by
    have hxlt := x.isLt
    have hne : x.val ≠ u.val := fun e ↦ hx (Fin.ext e)
    omega⟩

private theorem finPredSkip_monotone {n : ℕ} (u x y : Fin (n + 2)) (hx : x ≠ u) (hy : y ≠ u)
    (hxy : x ≤ y) : finPredSkip u x hx ≤ finPredSkip u y hy := by
  unfold finPredSkip
  split_ifs with h1 h2 h2
  · exact hxy
  · change x.val ≤ y.val - 1
    have : y.val ≠ u.val := fun e ↦ hy (Fin.ext e)
    omega
  · change x.val - 1 ≤ y.val
    have : x.val ≤ y.val := hxy
    omega
  · change x.val - 1 ≤ y.val - 1
    have : x.val ≤ y.val := hxy
    omega

private theorem succAbove_finPredSkip {n : ℕ} (u x : Fin (n + 2)) (hx : x ≠ u) :
    u.succAbove (finPredSkip u x hx) = x := by
  unfold finPredSkip
  split_ifs with h
  · rw [Fin.succAbove_of_castSucc_lt _ _ (by change x.val < u.val; exact h)]
    exact Fin.ext rfl
  · have hne : x.val ≠ u.val := fun e ↦ hx (Fin.ext e)
    rw [Fin.succAbove_of_le_castSucc _ _ (by change u.val ≤ x.val - 1; omega)]
    exact Fin.ext (by change x.val - 1 + 1 = x.val; omega)

private theorem cutLeftFiberMap_δ_mem_range {n : ℕ} (cut : ⦋n + 1⦌ ⟶ ⦋1⦌) (u : Fin (n + 2))
    {d : SimplexCategoryᵒᵖ} (x : (cutLeftFiber.{u} cut : SSet.{u}).obj d) :
    x ∈ Set.range ((cutLeftFiberMap.{u} (SimplexCategory.δ u) cut).app d) ↔
      u ∉ Set.range (SSet.stdSimplex.objEquiv x.val).toOrderHom := by
  constructor
  · rintro ⟨⟨y, hy⟩, hxy⟩ ⟨t, ht⟩
    have hval := congrArg (fun z ↦ (SSet.stdSimplex.objEquiv z.val).toOrderHom t) hxy
    dsimp only [cutLeftFiberMap] at hval
    have hne : u.succAbove ((SSet.stdSimplex.objEquiv y).toOrderHom t) ≠ u :=
      Fin.succAbove_ne u _
    exact hne (hval.trans ht)
  · intro hu
    have hfac : ∀ t, (SSet.stdSimplex.objEquiv x.val).toOrderHom t ≠ u :=
      fun t ht ↦ hu ⟨t, ht⟩
    let g : d.unop ⟶ ⦋n⦌ :=
      SimplexCategory.Hom.mk
        ⟨fun t ↦ finPredSkip u ((SSet.stdSimplex.objEquiv x.val).toOrderHom t) (hfac t),
         fun _ _ h ↦ finPredSkip_monotone u _ _ _ _
           ((SSet.stdSimplex.objEquiv x.val).toOrderHom.monotone h)⟩
    have hg : g ≫ SimplexCategory.δ u = SSet.stdSimplex.objEquiv x.val := by
      ext t
      exact congrArg Fin.val (succAbove_finPredSkip u _ (hfac t))
    refine ⟨⟨SSet.stdSimplex.objEquiv.symm g, fun t ↦ ?_⟩, ?_⟩
    · change ((g ≫ SimplexCategory.δ u) ≫ cut).toOrderHom t = 0
      rw [hg]; exact x.property t
    · apply Subtype.ext
      apply SSet.stdSimplex.objEquiv.injective
      change g ≫ SimplexCategory.δ u = SSet.stdSimplex.objEquiv x.val
      exact hg

private theorem cutRightFiberMap_δ_mem_range {n : ℕ} (cut : ⦋n + 1⦌ ⟶ ⦋1⦌) (u : Fin (n + 2))
    {d : SimplexCategoryᵒᵖ} (x : (cutRightFiber.{u} cut : SSet.{u}).obj d) :
    x ∈ Set.range ((cutRightFiberMap.{u} (SimplexCategory.δ u) cut).app d) ↔
      u ∉ Set.range (SSet.stdSimplex.objEquiv x.val).toOrderHom := by
  constructor
  · rintro ⟨⟨y, hy⟩, hxy⟩ ⟨t, ht⟩
    have hval := congrArg (fun z ↦ (SSet.stdSimplex.objEquiv z.val).toOrderHom t) hxy
    dsimp only [cutRightFiberMap] at hval
    have hne : u.succAbove ((SSet.stdSimplex.objEquiv y).toOrderHom t) ≠ u :=
      Fin.succAbove_ne u _
    exact hne (hval.trans ht)
  · intro hu
    have hfac : ∀ t, (SSet.stdSimplex.objEquiv x.val).toOrderHom t ≠ u :=
      fun t ht ↦ hu ⟨t, ht⟩
    let g : d.unop ⟶ ⦋n⦌ :=
      SimplexCategory.Hom.mk
        ⟨fun t ↦ finPredSkip u ((SSet.stdSimplex.objEquiv x.val).toOrderHom t) (hfac t),
         fun _ _ h ↦ finPredSkip_monotone u _ _ _ _
           ((SSet.stdSimplex.objEquiv x.val).toOrderHom.monotone h)⟩
    have hg : g ≫ SimplexCategory.δ u = SSet.stdSimplex.objEquiv x.val := by
      ext t
      exact congrArg Fin.val (succAbove_finPredSkip u _ (hfac t))
    refine ⟨⟨SSet.stdSimplex.objEquiv.symm g, fun t ↦ ?_⟩, ?_⟩
    · change ((g ≫ SimplexCategory.δ u) ≫ cut).toOrderHom t = 1
      rw [hg]; exact x.property t
    · apply Subtype.ext
      apply SSet.stdSimplex.objEquiv.injective
      change g ≫ SimplexCategory.δ u = SSet.stdSimplex.objEquiv x.val
      exact hg

private abbrev tAug : SSet.{u} ⥤ LeanFormalizations.Quasicategories.AugmentedSSet.{u} :=
  LeanFormalizations.Quasicategories.terminalAugmentation

private abbrev jCutTerms (X Y : SSet.{u}) (d : SimplexCategoryᵒᵖ) (c : Fin (d.unop.len + 2)) :
    Type u :=
  LeanFormalizations.Quasicategories.simplicialJoinCutTerms X Y d c

private abbrev jDegEquiv (X Y : SSet.{u}) (d : SimplexCategoryᵒᵖ) :
    (Σ c : Fin (d.unop.len + 2), jCutTerms X Y d c) ≃ (simplicialJoin X Y).obj d :=
  LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv X Y d

private theorem terminalAugmentation_map_mem_range_iff {X Y : SSet.{u}} (f : X ⟶ Y)
    (m : AugmentedSimplexCategoryᵒᵖ) (y : (tAug.obj Y).obj m) :
    y ∈ Set.range ((tAug.map f).app m) ↔
      ∀ (k : SimplexCategory) (hm : m = op (WithInitial.of k)),
        Eq.mp (congrArg (tAug.obj Y).obj hm) y ∈ Set.range (f.app (op k)) := by
  rcases m with ⟨m⟩
  cases m with
  | star =>
    constructor
    · intro _ k hm; cases hm
    · intro _; exact ⟨PUnit.unit, rfl⟩
  | of k =>
    constructor
    · intro hy k' hm
      injection hm with hm'; injection hm' with hk
      subst hk
      exact hy
    · intro h
      exact h k rfl

private abbrev cutObjLeft (d : SimplexCategoryᵒᵖ) (c : Fin (d.unop.len + 2)) :
    AugmentedSimplexCategoryᵒᵖ :=
  (LeanFormalizations.Quasicategories.joinCutObject (WithInitial.of d.unop) c).left.1

private abbrev cutObjRight (d : SimplexCategoryᵒᵖ) (c : Fin (d.unop.len + 2)) :
    AugmentedSimplexCategoryᵒᵖ :=
  (LeanFormalizations.Quasicategories.joinCutObject (WithInitial.of d.unop) c).left.2

set_option backward.isDefEq.respectTransparency false in
private theorem cutJoinDomainMap_δ_mem_range_iff {n : ℕ} (cut : ⦋n + 1⦌ ⟶ ⦋1⦌) (u : Fin (n + 2))
    (d : SimplexCategoryᵒᵖ) (c : Fin (d.unop.len + 2))
    (z : jCutTerms (K ⊗ (cutLeftFiber.{u} cut : SSet.{u}))
      (L ⊗ (cutRightFiber.{u} cut : SSet.{u})) d c) :
    jDegEquiv _ _ d ⟨c, z⟩ ∈
        Set.range ((cutJoinDomainMap K L (SimplexCategory.δ u) cut).app d) ↔
      (∀ (k : SimplexCategory) (hL : cutObjLeft d c = op (WithInitial.of k)),
        u ∉ Set.range (SSet.stdSimplex.objEquiv
          (Eq.mp (congrArg (tAug.obj (K ⊗ cutLeftFiber cut)).obj hL) z.1).2.val).toOrderHom) ∧
      (∀ (k : SimplexCategory) (hR : cutObjRight d c = op (WithInitial.of k)),
        u ∉ Set.range (SSet.stdSimplex.objEquiv
          (Eq.mp (congrArg (tAug.obj (L ⊗ cutRightFiber cut)).obj hR) z.2).2.val).toOrderHom) := by
  dsimp only [jDegEquiv, jCutTerms, cutJoinDomainMap]
  erw [LeanFormalizations.Quasicategories.simplicialJoin_map_mem_range_iff]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · intro k hL
      have h1' := (terminalAugmentation_map_mem_range_iff _ _ _).1 h1 k hL
      rcases h1' with ⟨⟨k₀, x₀⟩, hx⟩
      have hx2 : (cutLeftFiberMap.{u} (SimplexCategory.δ u) cut).app (op k) x₀ =
          (Eq.mp (congrArg (tAug.obj (K ⊗ cutLeftFiber cut)).obj hL) z.1).2 :=
        congrArg Prod.snd hx
      exact (cutLeftFiberMap_δ_mem_range cut u _).1 ⟨x₀, hx2⟩
    · intro k hR
      have h2' := (terminalAugmentation_map_mem_range_iff _ _ _).1 h2 k hR
      rcases h2' with ⟨⟨l₀, y₀⟩, hy⟩
      have hy2 : (cutRightFiberMap.{u} (SimplexCategory.δ u) cut).app (op k) y₀ =
          (Eq.mp (congrArg (tAug.obj (L ⊗ cutRightFiber cut)).obj hR) z.2).2 :=
        congrArg Prod.snd hy
      exact (cutRightFiberMap_δ_mem_range cut u _).1 ⟨y₀, hy2⟩
  · rintro ⟨h1, h2⟩
    constructor
    · rw [terminalAugmentation_map_mem_range_iff]
      intro k hL
      obtain ⟨x₀, hx₀⟩ := (cutLeftFiberMap_δ_mem_range cut u
        (Eq.mp (congrArg (tAug.obj (K ⊗ cutLeftFiber cut)).obj hL) z.1).2).2
          (h1 k hL)
      exact ⟨((Eq.mp (congrArg (tAug.obj (K ⊗ cutLeftFiber cut)).obj hL) z.1).1, x₀),
        Prod.ext rfl hx₀⟩
    · rw [terminalAugmentation_map_mem_range_iff]
      intro k hR
      obtain ⟨y₀, hy₀⟩ := (cutRightFiberMap_δ_mem_range cut u
        (Eq.mp (congrArg (tAug.obj (L ⊗ cutRightFiber cut)).obj hR) z.2).2).2
          (h2 k hR)
      exact ⟨((Eq.mp (congrArg (tAug.obj (L ⊗ cutRightFiber cut)).obj hR) z.2).1, y₀),
        Prod.ext rfl hy₀⟩

private theorem tAug_map_eq_mp {X Y : SSet.{u}} (f : X ⟶ Y) {m : AugmentedSimplexCategoryᵒᵖ}
    {k : SimplexCategory} (hm : m = op (WithInitial.of k)) (x : (tAug.obj X).obj m) :
    Eq.mp (congrArg (tAug.obj Y).obj hm) ((tAug.map f).app m x) =
      f.app (op k) (Eq.mp (congrArg (tAug.obj X).obj hm) x) := by
  subst hm; rfl

private theorem cutJoinDomainMap_δ_inter_factor {n : ℕ} (cut : ⦋n + 2⦌ ⟶ ⦋1⦌)
    {u v : Fin (n + 3)} (huv : u < v)
    {d : SimplexCategoryᵒᵖ} {z : (cutJoinDomain K L cut).obj d}
    (hu : z ∈ Set.range ((cutJoinDomainMap K L (SimplexCategory.δ u) cut).app d))
    (hv : z ∈ Set.range ((cutJoinDomainMap K L (SimplexCategory.δ v) cut).app d)) :
    let u' : Fin (n + 2) := u.castLT (by have := v.isLt; have : u.val < v.val := huv; omega)
    z ∈ Set.range ((cutJoinDomainMap K L (SimplexCategory.δ u' ≫ SimplexCategory.δ v) cut).app d) := by
  intro u'
  obtain ⟨⟨c, p⟩, rfl⟩ := (jDegEquiv _ _ d).surjective z
  obtain ⟨huL, huR⟩ := (cutJoinDomainMap_δ_mem_range_iff cut u d c p).1 hu
  obtain ⟨w, hw0⟩ := hv
  obtain ⟨⟨cw, pw⟩, rfl⟩ := (jDegEquiv _ _ d).surjective w
  have hw := hw0
  dsimp only [jDegEquiv, jCutTerms, cutJoinDomainMap] at hw
  erw [LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv_map] at hw
  have hce : cw = c := congrArg Sigma.fst ((jDegEquiv _ _ d).injective hw)
  subst hce
  have hw' : jDegEquiv _ _ d ⟨cw, pw⟩ ∈
      Set.range ((cutJoinDomainMap K L (SimplexCategory.δ u') (SimplexCategory.δ v ≫ cut)).app d) := by
    rw [cutJoinDomainMap_δ_mem_range_iff]
    constructor
    · intro k hL
      rintro ⟨t, ht⟩
      have hpeq := eq_of_heq (Sigma.mk.inj ((jDegEquiv _ _ d).injective hw)).2
      have h1 : (cutLeftFiberMap.{u} (SimplexCategory.δ v) cut).app (op k)
          (Eq.mp (congrArg (tAug.obj (K ⊗ cutLeftFiber (SimplexCategory.δ v ≫ cut))).obj hL) pw.1).2 =
          (Eq.mp (congrArg (tAug.obj (K ⊗ cutLeftFiber cut)).obj hL) p.1).2 := by
        have h1' := congrArg (fun q ↦ (Eq.mp (congrArg (tAug.obj (K ⊗ cutLeftFiber cut)).obj hL) q.1).2) hpeq
        rw [tAug_map_eq_mp (K ◁ cutLeftFiberMap.{u} (SimplexCategory.δ v) cut) hL pw.1] at h1'
        exact h1'
      have hval : v.succAbove
          ((SSet.stdSimplex.objEquiv (Eq.mp (congrArg (tAug.obj (K ⊗ cutLeftFiber (SimplexCategory.δ v ≫ cut))).obj hL) pw.1).2.val).toOrderHom t) =
          (SSet.stdSimplex.objEquiv (Eq.mp (congrArg (tAug.obj (K ⊗ cutLeftFiber cut)).obj hL) p.1).2.val).toOrderHom t :=
        congrArg (fun x : (cutLeftFiber.{u} cut : SSet.{u}).obj (op k) ↦
          (SSet.stdSimplex.objEquiv x.val).toOrderHom t) h1
      rw [ht] at hval
      have hvu : v.succAbove u' = u := by
        rw [Fin.succAbove_of_castSucc_lt v u' (by change u.val < v.val; exact huv)]
        exact Fin.ext rfl
      rw [hvu] at hval
      exact huL k hL ⟨t, hval.symm⟩
    · intro k hR
      rintro ⟨t, ht⟩
      have hpeq := eq_of_heq (Sigma.mk.inj ((jDegEquiv _ _ d).injective hw)).2
      have h1 : (cutRightFiberMap.{u} (SimplexCategory.δ v) cut).app (op k)
          (Eq.mp (congrArg (tAug.obj (L ⊗ cutRightFiber (SimplexCategory.δ v ≫ cut))).obj hR) pw.2).2 =
          (Eq.mp (congrArg (tAug.obj (L ⊗ cutRightFiber cut)).obj hR) p.2).2 := by
        have h1' := congrArg (fun q ↦ (Eq.mp (congrArg (tAug.obj (L ⊗ cutRightFiber cut)).obj hR) q.2).2) hpeq
        rw [tAug_map_eq_mp (L ◁ cutRightFiberMap.{u} (SimplexCategory.δ v) cut) hR pw.2] at h1'
        exact h1'
      have hval : v.succAbove
          ((SSet.stdSimplex.objEquiv (Eq.mp (congrArg (tAug.obj (L ⊗ cutRightFiber (SimplexCategory.δ v ≫ cut))).obj hR) pw.2).2.val).toOrderHom t) =
          (SSet.stdSimplex.objEquiv (Eq.mp (congrArg (tAug.obj (L ⊗ cutRightFiber cut)).obj hR) p.2).2.val).toOrderHom t :=
        congrArg (fun x : (cutRightFiber.{u} cut : SSet.{u}).obj (op k) ↦
          (SSet.stdSimplex.objEquiv x.val).toOrderHom t) h1
      rw [ht] at hval
      have hvu : v.succAbove u' = u := by
        rw [Fin.succAbove_of_castSucc_lt v u' (by change u.val < v.val; exact huv)]
        exact Fin.ext rfl
      rw [hvu] at hval
      exact huR k hR ⟨t, hval.symm⟩
  obtain ⟨y, hy⟩ := hw'
  rw [cutJoinDomainMap_comp]
  refine ⟨y, ?_⟩
  change (cutJoinDomainMap K L (SimplexCategory.δ v) cut).app d
    ((cutJoinDomainMap K L (SimplexCategory.δ u') (SimplexCategory.δ v ≫ cut)).app d y) = _
  rw [hy]
  exact hw0

private theorem iso_hom_inv_app {X Y : SSet.{u}} (e : X ≅ Y) (d : SimplexCategoryᵒᵖ) (y : Y.obj d) :
    e.hom.app d (e.inv.app d y) = y :=
  ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id d) y

private theorem cutJoinDomain_horn_union_eq {n a b : ℕ} {i : Fin (n + 3)}
    (h0 : 0 < i) (hn : i < Fin.last (n + 2))
    (cut : ⦋n + 2⦌ ⟶ ⦋1⦌) (hab : a + b + 1 = n + 2)
    (hcut : ∀ j : Fin (n + 3), cut.toOrderHom j = 0 ↔ j.val ≤ a)
    (hi0 : cut.toOrderHom i = 0) :
    let i' : Fin (a + 1) := ⟨i.val, Nat.lt_succ_of_le ((hcut i).1 hi0)⟩
    let eL := surjectiveCutLeftFiberIso cut (by omega : a ≤ n + 2) hcut
    let eR := surjectiveCutRightFiberIso cut hab hcut
    let jL : K ⊗ (Λ[a, i'] : SSet.{u}) ⟶ K ⊗ (cutLeftFiber.{u} cut : SSet.{u}) :=
      K ◁ ((SSet.horn a i').ι ≫ eL.hom)
    let jR : L ⊗ (∂Δ[b] : SSet.{u}) ⟶ L ⊗ (cutRightFiber.{u} cut : SSet.{u}) :=
      L ◁ ((SSet.boundary b).ι ≫ eR.hom)
    SSet.Subcomplex.range (simplicialJoinBifunctor.map (jL ×ₘ 𝟙 _)) ⊔
        SSet.Subcomplex.range (simplicialJoinBifunctor.map (𝟙 _ ×ₘ jR)) =
      ⨆ (u : Fin (n + 3)) (_ : u ≠ i),
        SSet.Subcomplex.range (cutJoinDomainMap K L (SimplexCategory.δ u) cut) := by
  intro i' eL eR jL jR
  ext d z
  obtain ⟨⟨c, p⟩, rfl⟩ := (jDegEquiv _ _ d).surjective z
  have hRHS_iff :
      jDegEquiv _ _ d ⟨c, p⟩ ∈
          (⨆ (u : Fin (n + 3)) (_ : u ≠ i),
            SSet.Subcomplex.range (cutJoinDomainMap K L (SimplexCategory.δ u) cut)).obj d ↔
        ∃ (u : Fin (n + 3)), ∃ _ : u ≠ i,
          jDegEquiv _ _ d ⟨c, p⟩ ∈
            Set.range ((cutJoinDomainMap K L (SimplexCategory.δ u) cut).app d) := by
    simp only [Subfunctor.iSup_obj, Set.mem_iUnion, Subfunctor.range_obj]
  rw [hRHS_iff]
  change (_ ∈ Set.range ((simplicialJoinBifunctor.map (jL ×ₘ 𝟙 _)).app d) ∨
      _ ∈ Set.range ((simplicialJoinBifunctor.map (𝟙 _ ×ₘ jR)).app d)) ↔ _
  simp only [cutJoinDomainMap_δ_mem_range_iff]
  dsimp only [jDegEquiv, jCutTerms]
  erw [LeanFormalizations.Quasicategories.simplicialJoin_map_mem_range_iff,
    LeanFormalizations.Quasicategories.simplicialJoin_map_mem_range_iff]
  constructor
  · rintro (⟨hL, _⟩ | ⟨_, hR⟩)
    · by_cases hstar : (cutObjLeft d c).unop = WithInitial.star
      · have h1 : cutObjLeft d c = op WithInitial.star :=
          (Opposite.op_unop (cutObjLeft d c)).symm.trans (congrArg Opposite.op hstar)
        refine ⟨0, ne_of_lt h0, ⟨(fun k hLk ↦ by rw [h1] at hLk; cases hLk), fun k hR2 ↦ ?_⟩⟩
        rintro ⟨t, ht⟩
        have hmem := (Eq.mp (congrArg (tAug.obj (L ⊗ cutRightFiber cut)).obj hR2) p.2).2.property t
        change cut.toOrderHom _ = 1 at hmem
        rw [ht] at hmem
        exact (by decide : (1 : Fin 2) ≠ 0) (hmem.symm.trans ((hcut 0).2 (Nat.zero_le a)))
      · obtain ⟨k, hk⟩ : ∃ k : SimplexCategory, (cutObjLeft d c).unop = WithInitial.of k := by
          cases h : (cutObjLeft d c).unop with
          | star => exact (hstar h).elim
          | of k => exact ⟨k, rfl⟩
        have h1 : cutObjLeft d c = op (WithInitial.of k) :=
          (Opposite.op_unop (cutObjLeft d c)).symm.trans (congrArg Opposite.op hk)
        have hL' := (terminalAugmentation_map_mem_range_iff _ _ _).1 hL k h1
        rcases hL' with ⟨⟨k₀, ⟨α, hα⟩⟩, hkx⟩
        have hx2 : eL.hom.app (op k) α =
            (Eq.mp (congrArg (tAug.obj (K ⊗ cutLeftFiber cut)).obj h1) p.1).2 :=
          congrArg Prod.snd hkx
        rw [SSet.mem_horn_iff_notMem_range] at hα
        obtain ⟨v, hvi', hv⟩ := hα
        let u : Fin (n + 3) := ⟨v.val, by have := v.isLt; omega⟩
        have hui : u ≠ i := fun h ↦ hvi' (Fin.ext (congrArg (Fin.val : Fin (n + 3) → ℕ) h))
        refine ⟨u, hui, ⟨fun k' h1' ↦ ?_, fun k2 h2 ↦ ?_⟩⟩
        · have hk' : k' = k := by
            have := h1'.symm.trans h1
            injection this with h'; injection h'
          subst hk'
          rintro ⟨t, ht⟩
          apply hv
          refine ⟨t, Fin.ext ?_⟩
          have hval : ((SSet.stdSimplex.objEquiv α).toOrderHom t).val =
              ((SSet.stdSimplex.objEquiv (Eq.mp (congrArg (tAug.obj (K ⊗ cutLeftFiber cut)).obj h1) p.1).2.val).toOrderHom t).val :=
            congrArg (fun x : (cutLeftFiber.{u} cut : SSet.{u}).obj (op k') ↦
              ((SSet.stdSimplex.objEquiv x.val).toOrderHom t).val) hx2
          exact hval.trans (congrArg (Fin.val : Fin (n + 3) → ℕ) ht)
        · rintro ⟨t, ht⟩
          have hmem := (Eq.mp (congrArg (tAug.obj (L ⊗ cutRightFiber cut)).obj h2) p.2).2.property t
          change cut.toOrderHom _ = 1 at hmem
          rw [ht] at hmem
          have hu0 : cut.toOrderHom u = 0 := (hcut u).2 (Nat.le_of_lt_succ v.isLt)
          exact (by decide : (1 : Fin 2) ≠ 0) (hmem.symm.trans hu0)
    · by_cases hstar : (cutObjRight d c).unop = WithInitial.star
      · have h2 : cutObjRight d c = op WithInitial.star :=
          (Opposite.op_unop (cutObjRight d c)).symm.trans (congrArg Opposite.op hstar)
        refine ⟨Fin.last (n + 2), ne_of_gt hn, ⟨fun k1 h1 ↦ ?_, (fun k hRk ↦ by rw [h2] at hRk; cases hRk)⟩⟩
        rintro ⟨t, ht⟩
        have hmem := (Eq.mp (congrArg (tAug.obj (K ⊗ cutLeftFiber cut)).obj h1) p.1).2.property t
        change cut.toOrderHom _ = 0 at hmem
        rw [ht] at hmem
        have hle := (hcut (Fin.last (n + 2))).1 hmem
        change n + 2 ≤ a at hle
        omega
      · obtain ⟨k, hk⟩ : ∃ k : SimplexCategory, (cutObjRight d c).unop = WithInitial.of k := by
          cases h : (cutObjRight d c).unop with
          | star => exact (hstar h).elim
          | of k => exact ⟨k, rfl⟩
        have h2 : cutObjRight d c = op (WithInitial.of k) :=
          (Opposite.op_unop (cutObjRight d c)).symm.trans (congrArg Opposite.op hk)
        have hR' := (terminalAugmentation_map_mem_range_iff _ _ _).1 hR k h2
        rcases hR' with ⟨⟨l₀, ⟨β, hβ⟩⟩, hly⟩
        have hy2 : eR.hom.app (op k) β =
            (Eq.mp (congrArg (tAug.obj (L ⊗ cutRightFiber cut)).obj h2) p.2).2 :=
          congrArg Prod.snd hly
        rw [SSet.mem_boundary_iff_notMem_range] at hβ
        obtain ⟨v, hv⟩ := hβ
        let u : Fin (n + 3) := ⟨a + 1 + v.val, by have := v.isLt; omega⟩
        have hui : u ≠ i := by
          intro h
          have hi_le : i.val ≤ a := (hcut i).1 hi0
          have hv_eq := congrArg (Fin.val : Fin (n + 3) → ℕ) h
          dsimp only [u] at hv_eq
          omega
        refine ⟨u, hui, ⟨fun k1 h1 ↦ ?_, fun k' h2' ↦ ?_⟩⟩
        · rintro ⟨t, ht⟩
          have hmem := (Eq.mp (congrArg (tAug.obj (K ⊗ cutLeftFiber cut)).obj h1) p.1).2.property t
          change cut.toOrderHom _ = 0 at hmem
          rw [ht] at hmem
          have hle := (hcut u).1 hmem
          dsimp only [u] at hle
          omega
        · have hk' : k' = k := by
            have := h2'.symm.trans h2
            injection this with h'; injection h'
          subst hk'
          rintro ⟨t, ht⟩
          apply hv
          refine ⟨t, Fin.ext ?_⟩
          have hval : a + 1 + ((SSet.stdSimplex.objEquiv β).toOrderHom t).val =
              ((SSet.stdSimplex.objEquiv (Eq.mp (congrArg (tAug.obj (L ⊗ cutRightFiber cut)).obj h2) p.2).2.val).toOrderHom t).val :=
            congrArg (fun x : (cutRightFiber.{u} cut : SSet.{u}).obj (op k') ↦
              ((SSet.stdSimplex.objEquiv x.val).toOrderHom t).val) hy2
          have hveq : a + 1 + ((SSet.stdSimplex.objEquiv β).toOrderHom t).val = a + 1 + v.val :=
            hval.trans (congrArg (Fin.val : Fin (n + 3) → ℕ) ht)
          change ((SSet.stdSimplex.objEquiv β).toOrderHom t).val = v.val
          omega
  · rintro ⟨u, hui, huL, huR⟩
    by_cases hua : u.val ≤ a
    · left
      refine ⟨?_, ⟨p.2, by rw [CategoryTheory.Functor.map_id]; rfl⟩⟩
      rw [terminalAugmentation_map_mem_range_iff]
      intro k h1
      let x := (Eq.mp (congrArg (tAug.obj (K ⊗ cutLeftFiber cut)).obj h1) p.1).2
      let α : (Δ[a] : SSet.{u}).obj (op k) := eL.inv.app (op k) x
      have hα : α ∈ (Λ[a, i'] : SSet.Subcomplex (Δ[a] : SSet.{u})).obj (op k) := by
        rw [SSet.mem_horn_iff_notMem_range]
        refine ⟨⟨u.val, Nat.lt_succ_of_le hua⟩,
          fun (h : (⟨u.val, Nat.lt_succ_of_le hua⟩ : Fin (a + 1)) = i') ↦
            hui (Fin.ext (congrArg (Fin.val : Fin (a + 1) → ℕ) h)), ?_⟩
        rintro ⟨t, ht⟩
        apply huL k h1
        refine ⟨t, Fin.ext ?_⟩
        have hval : ((SSet.stdSimplex.objEquiv x.val).toOrderHom t).val =
            ((SSet.stdSimplex.objEquiv α).toOrderHom t).val := rfl
        exact hval.trans (congrArg (Fin.val : Fin (a + 1) → ℕ) ht)
      have heL : eL.hom.app (op k) α = x := iso_hom_inv_app eL (op k) x
      exact ⟨((Eq.mp (congrArg (tAug.obj (K ⊗ cutLeftFiber cut)).obj h1) p.1).1, ⟨α, hα⟩),
        Prod.ext rfl heL⟩
    · right
      refine ⟨⟨p.1, by rw [CategoryTheory.Functor.map_id]; rfl⟩, ?_⟩
      rw [terminalAugmentation_map_mem_range_iff]
      intro k h2
      let y := (Eq.mp (congrArg (tAug.obj (L ⊗ cutRightFiber cut)).obj h2) p.2).2
      let β : (Δ[b] : SSet.{u}).obj (op k) := eR.inv.app (op k) y
      have hβ : β ∈ (∂Δ[b] : SSet.Subcomplex (Δ[b] : SSet.{u})).obj (op k) := by
        rw [SSet.mem_boundary_iff_notMem_range]
        refine ⟨⟨u.val - (a + 1), by have := u.isLt; omega⟩, ?_⟩
        rintro ⟨t, ht⟩
        apply huR k h2
        refine ⟨t, Fin.ext ?_⟩
        have hgt : a < ((SSet.stdSimplex.objEquiv y.val).toOrderHom t).val := by
          by_contra hle
          have h0' := (hcut _).2 (Nat.le_of_not_lt hle)
          exact (by decide : (1 : Fin 2) ≠ 0) ((y.property t).symm.trans h0')
        have hsub : ((SSet.stdSimplex.objEquiv y.val).toOrderHom t).val - (a + 1) = u.val - (a + 1) :=
          (show ((SSet.stdSimplex.objEquiv y.val).toOrderHom t).val - (a + 1) =
            ((SSet.stdSimplex.objEquiv β).toOrderHom t).val from rfl).trans
            (congrArg (Fin.val : Fin (b + 1) → ℕ) ht)
        have hua' : a < u.val := Nat.lt_of_not_ge hua
        dsimp only [y] at hgt hsub
        omega
      have heR : eR.hom.app (op k) β = y := iso_hom_inv_app eR (op k) y
      exact ⟨((Eq.mp (congrArg (tAug.obj (L ⊗ cutRightFiber cut)).obj h2) p.2).1, ⟨β, hβ⟩),
        Prod.ext rfl heR⟩

private theorem isRightAnodyne_of_iso_comp {A B C : SSet.{u}} {i : A ⟶ B} (hi : IsRightAnodyne i)
    (e : B ≅ C) : IsRightAnodyne (i ≫ e.hom) := by
  rw [isRightAnodyne_iff_rightAnodyneExtensions] at hi ⊢
  intro X Y g hg
  have : HasLiftingProperty i g := hi g hg
  have : HasLiftingProperty e.hom g := inferInstance
  exact inferInstance

private theorem isRightAnodyne_range_ι_of_mono {A B : SSet.{u}} (j : A ⟶ B) [Mono j]
    (hj : IsRightAnodyne j) :
    IsRightAnodyne (SSet.Subcomplex.range j).ι := by
  let S := SSet.Subcomplex.range j
  let liftJ : A ⟶ (S : SSet.{u}) := S.lift j le_rfl
  have hlift : liftJ ≫ S.ι = j := SSet.Subcomplex.lift_ι j le_rfl
  have : Mono liftJ := mono_of_mono_fac hlift
  have : Epi liftJ := by
    apply (NatTrans.epi_iff_epi_app _).2
    intro d
    rw [epi_iff_surjective]
    rintro ⟨y, x, rfl⟩
    exact ⟨x, Subtype.ext rfl⟩
  have : IsIso liftJ := isIso_of_mono_of_epi liftJ
  rw [isRightAnodyne_iff_rightAnodyneExtensions] at hj ⊢
  intro X Y g hg
  have : HasLiftingProperty j g := hj g hg
  have hfac : inv liftJ ≫ j = S.ι := by
    rw [← hlift, IsIso.inv_hom_id_assoc]
  rw [← hfac]
  have : HasLiftingProperty (inv liftJ) g := inferInstance
  exact inferInstance

private theorem range_comp_of_epi {X Y Z : SSet.{u}} (e : X ⟶ Y) [Epi e] (f : Y ⟶ Z) :
    SSet.Subcomplex.range (e ≫ f) = SSet.Subcomplex.range f := by
  ext d z
  change z ∈ Set.range ((e ≫ f).app d) ↔ z ∈ Set.range (f.app d)
  constructor
  · rintro ⟨x, rfl⟩; exact ⟨e.app d x, rfl⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := (epi_iff_surjective (e.app d)).1
      ((NatTrans.epi_iff_epi_app e).1 inferInstance d) y
    exact ⟨x, rfl⟩

private theorem innerAnodyneExtensions_cutJoinDomain_horn_union {n a b : ℕ} {i : Fin (n + 3)}
    (h0 : 0 < i) (hn : i < Fin.last (n + 2))
    (cut : ⦋n + 2⦌ ⟶ ⦋1⦌) (hab : a + b + 1 = n + 2)
    (hcut : ∀ j : Fin (n + 3), cut.toOrderHom j = 0 ↔ j.val ≤ a)
    (hi0 : cut.toOrderHom i = 0) :
    SSet.innerAnodyneExtensions
      (⨆ (u : Fin (n + 3)) (_ : u ≠ i),
        SSet.Subcomplex.range (cutJoinDomainMap K L (SimplexCategory.δ u) cut)).ι := by
  have ha1 : 1 ≤ a := by
    have h1 : 0 < i.val := h0
    have h2 : i.val ≤ a := (hcut i).1 hi0
    omega
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  let i' : Fin (a' + 2) := ⟨i.val, Nat.lt_succ_of_le ((hcut i).1 hi0)⟩
  have hi'0 : 0 < i' := h0
  have hHornRA : IsRightAnodyne (SSet.horn.{u} (a' + 1) i').ι := by
    rw [isRightAnodyne_iff_rightAnodyneExtensions]
    intro X Y g hg
    exact hg _ (rightHornInclusions.intro i' hi'0)
  let eL := surjectiveCutLeftFiberIso.{u} cut (by omega : a' + 1 ≤ n + 2) hcut
  let eR := surjectiveCutRightFiberIso.{u} cut hab hcut
  let jL : K ⊗ (Λ[a' + 1, i'] : SSet.{u}) ⟶ K ⊗ (cutLeftFiber.{u} cut : SSet.{u}) :=
    K ◁ ((SSet.horn (a' + 1) i').ι ≫ eL.hom)
  let jR : L ⊗ (∂Δ[b] : SSet.{u}) ⟶ L ⊗ (cutRightFiber.{u} cut : SSet.{u}) :=
    L ◁ ((SSet.boundary b).ι ≫ eR.hom)
  have hjL_eq : jL = (K ◁ (SSet.horn (a' + 1) i').ι) ≫ (K ◁ eL.hom) :=
    MonoidalCategory.whiskerLeft_comp K _ _
  have hjL_ra : IsRightAnodyne jL := by
    rw [hjL_eq]
    exact isRightAnodyne_of_iso_comp (hHornRA.whiskerLeft K) (MonoidalCategory.whiskerLeftIso K eL)
  have : Mono jL := mono_whiskerLeft_sset K ((SSet.horn (a' + 1) i').ι ≫ eL.hom)
  have : Mono jR := mono_whiskerLeft_sset L ((SSet.boundary b).ι ≫ eR.hom)
  let A := SSet.Subcomplex.range jL
  let B := SSet.Subcomplex.range jR
  have hA_ra : IsRightAnodyne A.ι := isRightAnodyne_range_ι_of_mono jL hjL_ra
  let R := L ⊗ (cutRightFiber.{u} cut : SSet.{u})
  let L0 := K ⊗ (cutLeftFiber.{u} cut : SSet.{u})
  have hrangeA : SSet.Subcomplex.range (simplicialJoinBifunctor.map (A.ι ×ₘ 𝟙 R)) =
      SSet.Subcomplex.range (simplicialJoinBifunctor.map (jL ×ₘ 𝟙 R)) := by
    have hfac : A.lift jL le_rfl ≫ A.ι = jL := SSet.Subcomplex.lift_ι jL le_rfl
    have : Mono (A.lift jL le_rfl) := mono_of_mono_fac hfac
    have : Epi (A.lift jL le_rfl) := by
      apply (NatTrans.epi_iff_epi_app _).2; intro d; rw [epi_iff_surjective]
      rintro ⟨y, x, rfl⟩; exact ⟨x, Subtype.ext rfl⟩
    have : IsIso (A.lift jL le_rfl) := isIso_of_mono_of_epi _
    have hmap : simplicialJoinBifunctor.map (jL ×ₘ 𝟙 R) =
        simplicialJoinBifunctor.map (A.lift jL le_rfl ×ₘ 𝟙 R) ≫
          simplicialJoinBifunctor.map (A.ι ×ₘ 𝟙 R) := by
      rw [← Functor.map_comp]; congr 1
    have : IsIso (simplicialJoinBifunctor.map (A.lift jL le_rfl ×ₘ 𝟙 R)) := by
      have : IsIso (A.lift jL le_rfl ×ₘ 𝟙 R) :=
        ⟨⟨inv (A.lift jL le_rfl) ×ₘ 𝟙 R, by ext <;> simp, by ext <;> simp⟩⟩
      exact Functor.map_isIso simplicialJoinBifunctor _
    rw [hmap, range_comp_of_epi]
  have hrangeB : SSet.Subcomplex.range (simplicialJoinBifunctor.map (𝟙 L0 ×ₘ B.ι)) =
      SSet.Subcomplex.range (simplicialJoinBifunctor.map (𝟙 L0 ×ₘ jR)) := by
    have hfac : B.lift jR le_rfl ≫ B.ι = jR := SSet.Subcomplex.lift_ι jR le_rfl
    have : Mono (B.lift jR le_rfl) := mono_of_mono_fac hfac
    have : Epi (B.lift jR le_rfl) := by
      apply (NatTrans.epi_iff_epi_app _).2; intro d; rw [epi_iff_surjective]
      rintro ⟨y, x, rfl⟩; exact ⟨x, Subtype.ext rfl⟩
    have : IsIso (B.lift jR le_rfl) := isIso_of_mono_of_epi _
    have hmap : simplicialJoinBifunctor.map (𝟙 L0 ×ₘ jR) =
        simplicialJoinBifunctor.map (𝟙 L0 ×ₘ B.lift jR le_rfl) ≫
          simplicialJoinBifunctor.map (𝟙 L0 ×ₘ B.ι) := by
      rw [← Functor.map_comp]; congr 1
    have : IsIso (simplicialJoinBifunctor.map (𝟙 L0 ×ₘ B.lift jR le_rfl)) := by
      have : IsIso (𝟙 L0 ×ₘ B.lift jR le_rfl) :=
        ⟨⟨𝟙 L0 ×ₘ inv (B.lift jR le_rfl), by ext <;> simp, by ext <;> simp⟩⟩
      exact Functor.map_isIso simplicialJoinBifunctor _
    rw [hmap, range_comp_of_epi]
  let Q := ⨆ (u : Fin (n + 3)) (_ : u ≠ i),
    SSet.Subcomplex.range (cutJoinDomainMap K L (SimplexCategory.δ u) cut)
  have hQ : SSet.Subcomplex.range (simplicialJoinBifunctor.map (A.ι ×ₘ 𝟙 R)) ⊔
      SSet.Subcomplex.range (simplicialJoinBifunctor.map (𝟙 L0 ×ₘ B.ι)) = Q := by
    rw [hrangeA, hrangeB]
    exact cutJoinDomain_horn_union_eq (K := K) (L := L) h0 hn cut hab hcut hi0
  have hpo := simplicialJoin_subcomplex_isPushout A B hQ
  exact innerAnodyneExtensions_of_isPushout_rightAnodyne_join A.ι hA_ra B.ι hpo.flip
    (SSet.Subcomplex.lift_ι _ _) (SSet.Subcomplex.lift_ι _ _)

private theorem restrict_eqToHom_ext {m₁ m₂ : SimplexCategory} (g : m₁ ⟶ m₂)
    (s : JoinMappingBridgeSimplex p q m₂) {c : m₂ ⟶ ⦋1⦌} (hc : s.cut = c) :
    cutJoinDomainMap K L g c ≫ eqToHom (congrArg (cutJoinDomain K L) hc.symm) ≫ s.ext =
      eqToHom (congrArg (cutJoinDomain K L)
        ((congrArg (g ≫ ·) hc.symm).trans (JoinMappingBridgeSimplex.restrict_cut p q g s).symm)) ≫
        (JoinMappingBridgeSimplex.restrict p q g s).ext := by
  rcases s with ⟨cs, vs, hls, hrs⟩
  dsimp only at hc
  subst hc
  rw [eqToHom_refl, Category.id_comp, JoinMappingBridgeSimplex.restrict_ext]
  change cutJoinDomainMap K L g cs ≫ _ =
    eqToHom (rfl : cutJoinDomain K L (g ≫ cs) = cutJoinDomain K L (g ≫ cs)) ≫
      cutJoinDomainMap K L g cs ≫ _
  rw [eqToHom_refl, Category.id_comp]

private theorem eqToHom_cutJoinDomainMap_of_eq {m n : SimplexCategory} {g₁ g₂ : m ⟶ n}
    (hg : g₁ = g₂) (cut : n ⟶ ⦋1⦌) :
    eqToHom (congrArg (cutJoinDomain K L) (by rw [hg])) ≫ cutJoinDomainMap K L g₂ cut =
      cutJoinDomainMap K L g₁ cut := by
  subst hg; simp

private theorem eqToHom_trans_ext_eq {m : SimplexCategory} {c₀ c₁ c₂ : m ⟶ ⦋1⦌}
    (h₀₁ : c₀ = c₁) (h₁₂ : c₁ = c₂) (e : cutJoinDomain K L c₂ ⟶ C) :
    eqToHom (congrArg (cutJoinDomain K L) h₀₁) ≫
        eqToHom (congrArg (cutJoinDomain K L) h₁₂) ≫ e =
      eqToHom (congrArg (cutJoinDomain K L) (h₀₁.trans h₁₂)) ≫ e := by
  rw [← Category.assoc, eqToHom_trans]

private theorem face_glue_agree {n : ℕ} {i : Fin (n + 3)}
    (f : (Λ[n + 2, i] : SSet.{u}) ⟶ joinMappingBridge p q)
    (cut : ⦋n + 2⦌ ⟶ ⦋1⦌)
    (hcut : Λ[n + 2, i].ι ≫ SSet.stdSimplex.map cut = f ≫ joinMappingBridgeProjection p q)
    {u v : Fin (n + 3)} (hu : u ≠ i) (hv : v ≠ i)
    {d : SimplexCategoryᵒᵖ}
    {x : (cutJoinDomain K L (SimplexCategory.δ u ≫ cut)).obj d}
    {y : (cutJoinDomain K L (SimplexCategory.δ v ≫ cut)).obj d}
    (hxy : (cutJoinDomainMap K L (SimplexCategory.δ u) cut).app d x =
      (cutJoinDomainMap K L (SimplexCategory.δ v) cut).app d y) :
    have hcu : (f.app (op ⦋n + 1⦌) (SSet.horn.face i u hu)).cut = SimplexCategory.δ u ≫ cut :=
      joinMappingBridge_horn_cut_eq p q f cut hcut (SSet.horn.face i u hu)
    have hcv : (f.app (op ⦋n + 1⦌) (SSet.horn.face i v hv)).cut = SimplexCategory.δ v ≫ cut :=
      joinMappingBridge_horn_cut_eq p q f cut hcut (SSet.horn.face i v hv)
    (eqToHom (congrArg (cutJoinDomain K L) hcu.symm) ≫
        (f.app (op ⦋n + 1⦌) (SSet.horn.face i u hu)).ext).app d x =
      (eqToHom (congrArg (cutJoinDomain K L) hcv.symm) ≫
        (f.app (op ⦋n + 1⦌) (SSet.horn.face i v hv)).ext).app d y := by
  intro hcu hcv
  have hlt_case : ∀ {a b : Fin (n + 3)} (hab : a < b) (ha : a ≠ i) (hb : b ≠ i)
      (hca : (f.app (op ⦋n + 1⦌) (SSet.horn.face i a ha)).cut = SimplexCategory.δ a ≫ cut)
      (hcb : (f.app (op ⦋n + 1⦌) (SSet.horn.face i b hb)).cut = SimplexCategory.δ b ≫ cut)
      {xa : (cutJoinDomain K L (SimplexCategory.δ a ≫ cut)).obj d}
      {xb : (cutJoinDomain K L (SimplexCategory.δ b ≫ cut)).obj d}
      (hxab : (cutJoinDomainMap K L (SimplexCategory.δ a) cut).app d xa =
        (cutJoinDomainMap K L (SimplexCategory.δ b) cut).app d xb),
      (eqToHom (congrArg (cutJoinDomain K L) hca.symm) ≫
          (f.app (op ⦋n + 1⦌) (SSet.horn.face i a ha)).ext).app d xa =
        (eqToHom (congrArg (cutJoinDomain K L) hcb.symm) ≫
          (f.app (op ⦋n + 1⦌) (SSet.horn.face i b hb)).ext).app d xb := by
    intro a b hab ha hb hca hcb xa xb hxab
    let a' : Fin (n + 2) := a.castLT (by have := b.isLt; have : a.val < b.val := hab; omega)
    let b' : Fin (n + 2) := b.pred (by
      intro h; have : a.val < b.val := hab; have hb0 : b.val = 0 := congrArg Fin.val h; omega)
    have hcomp : SimplexCategory.δ a' ≫ SimplexCategory.δ b =
        SimplexCategory.δ b' ≫ SimplexCategory.δ a := by
      have hle : a' ≤ b' := by
        have : a.val < b.val := hab
        change a.val ≤ b.val - 1; omega
      have h1 := SimplexCategory.δ_comp_δ hle
      have hsa : a'.castSucc = a := Fin.ext rfl
      have hsb : b'.succ = b := Fin.succ_pred b _
      rw [hsa, hsb] at h1
      exact h1
    obtain ⟨w, hw⟩ := cutJoinDomainMap_δ_inter_factor (K := K) (L := L) cut hab
      ⟨xa, rfl⟩ ⟨xb, hxab.symm⟩
    have hxb : xb = (cutJoinDomainMap K L (SimplexCategory.δ a') (SimplexCategory.δ b ≫ cut)).app d w := by
      have hMb : Mono (cutJoinDomainMap K L (SimplexCategory.δ b) cut) :=
        cutJoinDomainMap_mono K L (SimplexCategory.δ b) (Fin.succAbove_right_injective) cut
      apply (mono_iff_injective ((cutJoinDomainMap K L (SimplexCategory.δ b) cut).app d)).1
        ((NatTrans.mono_iff_mono_app _).1 hMb d)
      rw [← hxab]
      have hstep : (cutJoinDomainMap K L (SimplexCategory.δ b) cut).app d
          ((cutJoinDomainMap K L (SimplexCategory.δ a') (SimplexCategory.δ b ≫ cut)).app d w) =
          (cutJoinDomainMap K L (SimplexCategory.δ a' ≫ SimplexCategory.δ b) cut).app d w := by
        rw [cutJoinDomainMap_comp]; rfl
      exact hw.symm.trans hstep.symm
    let eW : cutJoinDomain K L ((SimplexCategory.δ a' ≫ SimplexCategory.δ b) ≫ cut) ⟶
        cutJoinDomain K L (SimplexCategory.δ b' ≫ SimplexCategory.δ a ≫ cut) :=
      eqToHom (congrArg (cutJoinDomain K L) (by rw [hcomp, Category.assoc]))
    have hxa : xa = (cutJoinDomainMap K L (SimplexCategory.δ b') (SimplexCategory.δ a ≫ cut)).app d
        (eW.app d w) := by
      have hMa : Mono (cutJoinDomainMap K L (SimplexCategory.δ a) cut) :=
        cutJoinDomainMap_mono K L (SimplexCategory.δ a) (Fin.succAbove_right_injective) cut
      apply (mono_iff_injective ((cutJoinDomainMap K L (SimplexCategory.δ a) cut).app d)).1
        ((NatTrans.mono_iff_mono_app _).1 hMa d)
      have hstep : eW ≫
          cutJoinDomainMap K L (SimplexCategory.δ b') (SimplexCategory.δ a ≫ cut) ≫
          cutJoinDomainMap K L (SimplexCategory.δ a) cut =
          cutJoinDomainMap K L (SimplexCategory.δ a' ≫ SimplexCategory.δ b) cut := by
        have hcompMap : cutJoinDomainMap K L (SimplexCategory.δ b') (SimplexCategory.δ a ≫ cut) ≫
            cutJoinDomainMap K L (SimplexCategory.δ a) cut =
            cutJoinDomainMap K L (SimplexCategory.δ b' ≫ SimplexCategory.δ a) cut :=
          (cutJoinDomainMap_comp K L (SimplexCategory.δ b') (SimplexCategory.δ a) cut).symm
        rw [hcompMap]
        exact eqToHom_cutJoinDomainMap_of_eq (K := K) (L := L) hcomp cut
      exact hw.symm.trans (ConcreteCategory.congr_hom (NatTrans.congr_app hstep.symm d) w)
    have hface_eq : (Λ[n + 2, i] : SSet.{u}).map (SimplexCategory.δ b').op (SSet.horn.face i a ha) =
        (Λ[n + 2, i] : SSet.{u}).map (SimplexCategory.δ a').op (SSet.horn.face i b hb) := by
      apply Subtype.ext
      apply SSet.stdSimplex.objEquiv.injective
      change SimplexCategory.δ b' ≫ SimplexCategory.δ a = SimplexCategory.δ a' ≫ SimplexCategory.δ b
      exact hcomp.symm
    have hf_eq : JoinMappingBridgeSimplex.restrict p q (SimplexCategory.δ b')
          (f.app (op ⦋n + 1⦌) (SSet.horn.face i a ha)) =
        JoinMappingBridgeSimplex.restrict p q (SimplexCategory.δ a')
          (f.app (op ⦋n + 1⦌) (SSet.horn.face i b hb)) := by
      have h1 : f.app (op ⦋n⦌) ((Λ[n + 2, i] : SSet.{u}).map (SimplexCategory.δ b').op
          (SSet.horn.face i a ha)) =
          JoinMappingBridgeSimplex.restrict p q (SimplexCategory.δ b')
            (f.app (op ⦋n + 1⦌) (SSet.horn.face i a ha)) :=
        f.naturality_apply (SimplexCategory.δ b').op (SSet.horn.face i a ha)
      have h2 : f.app (op ⦋n⦌) ((Λ[n + 2, i] : SSet.{u}).map (SimplexCategory.δ a').op
          (SSet.horn.face i b hb)) =
          JoinMappingBridgeSimplex.restrict p q (SimplexCategory.δ a')
            (f.app (op ⦋n + 1⦌) (SSet.horn.face i b hb)) :=
        f.naturality_apply (SimplexCategory.δ a').op (SSet.horn.face i b hb)
      rw [← h1, ← h2, hface_eq]
    have hext_eq : eW ≫
          cutJoinDomainMap K L (SimplexCategory.δ b') (SimplexCategory.δ a ≫ cut) ≫
          eqToHom (congrArg (cutJoinDomain K L) hca.symm) ≫
          (f.app (op ⦋n + 1⦌) (SSet.horn.face i a ha)).ext =
        cutJoinDomainMap K L (SimplexCategory.δ a') (SimplexCategory.δ b ≫ cut) ≫
          eqToHom (congrArg (cutJoinDomain K L) hcb.symm) ≫
          (f.app (op ⦋n + 1⦌) (SSet.horn.face i b hb)).ext := by
      let sa : JoinMappingBridgeSimplex p q ⦋n + 1⦌ := f.app (op ⦋n + 1⦌) (SSet.horn.face i a ha)
      let sb : JoinMappingBridgeSimplex p q ⦋n + 1⦌ := f.app (op ⦋n + 1⦌) (SSet.horn.face i b hb)
      have h1 := restrict_eqToHom_ext p q (SimplexCategory.δ b') sa hca
      have h2 := restrict_eqToHom_ext p q (SimplexCategory.δ a') sb hcb
      rw [h1, h2]
      dsimp only [eW]
      have hsub : ∀ {m : SimplexCategory} {c₀ c₁ : m ⟶ ⦋1⦌}
          {r₁ r₂ : JoinMappingBridgeSimplex p q m} (hr : r₁ = r₂)
          (h₀₁ : c₀ = c₁) (h₁ : c₁ = r₁.cut) (h₂ : c₀ = r₂.cut),
          eqToHom (congrArg (cutJoinDomain K L) h₀₁) ≫
            eqToHom (congrArg (cutJoinDomain K L) h₁) ≫ r₁.ext =
          eqToHom (congrArg (cutJoinDomain K L) h₂) ≫ r₂.ext := by
        rintro _ _ _ _ _ rfl rfl _ _
        simp only [eqToHom_refl, Category.id_comp]
      exact hsub hf_eq
        (by rw [hcomp, Category.assoc])
        (by
          change SimplexCategory.δ b' ≫ SimplexCategory.δ a ≫ cut =
            (JoinMappingBridgeSimplex.restrict p q (SimplexCategory.δ b') sa).cut
          rw [JoinMappingBridgeSimplex.restrict_cut]
          exact congrArg (SimplexCategory.δ b' ≫ ·) hca.symm)
        (by
          change (SimplexCategory.δ a' ≫ SimplexCategory.δ b) ≫ cut =
            (JoinMappingBridgeSimplex.restrict p q (SimplexCategory.δ a') sb).cut
          rw [JoinMappingBridgeSimplex.restrict_cut, Category.assoc]
          exact congrArg (SimplexCategory.δ a' ≫ ·) hcb.symm)
    rw [hxa, hxb]
    have hcompL : (eqToHom (congrArg (cutJoinDomain K L) hca.symm) ≫
          (f.app (op ⦋n + 1⦌) (SSet.horn.face i a ha)).ext).app d
          ((cutJoinDomainMap K L (SimplexCategory.δ b') (SimplexCategory.δ a ≫ cut)).app d
            (eW.app d w)) =
        (eW ≫
          cutJoinDomainMap K L (SimplexCategory.δ b') (SimplexCategory.δ a ≫ cut) ≫
          eqToHom (congrArg (cutJoinDomain K L) hca.symm) ≫
          (f.app (op ⦋n + 1⦌) (SSet.horn.face i a ha)).ext).app d w := rfl
    rw [hcompL, hext_eq]
    rfl
  rcases lt_trichotomy u v with huv | rfl | hvu
  · exact hlt_case huv hu hv hcu hcv hxy
  · have hMu : Mono (cutJoinDomainMap K L (SimplexCategory.δ u) cut) :=
      cutJoinDomainMap_mono K L (SimplexCategory.δ u) (Fin.succAbove_right_injective) cut
    have hxeq : x = y :=
      (mono_iff_injective ((cutJoinDomainMap K L (SimplexCategory.δ u) cut).app d)).1
        ((NatTrans.mono_iff_mono_app _).1 hMu d) hxy
    subst hxeq
    rfl
  · exact (hlt_case hvu hv hu hcv hcu hxy.symm).symm

private theorem yonedaEquiv_stdSimplex_map_comp {X : SSet.{u}} {m n : SimplexCategory}
    (g : m ⟶ n) (s : X.obj (op n)) :
    SSet.yonedaEquiv (SSet.stdSimplex.map g ≫ SSet.yonedaEquiv.symm s) = X.map g.op s := by
  have h := SSet.yonedaEquiv_symm_naturality_left (X := X) g s
  apply SSet.yonedaEquiv.symm.injective
  rw [Equiv.symm_apply_apply]
  exact h

private theorem innerHornFilling_surjective_zero [C.Quasicategory] {n : ℕ} {i : Fin (n + 3)}
    (h0 : 0 < i) (hn : i < Fin.last (n + 2))
    (f : (Λ[n + 2, i] : SSet.{u}) ⟶ joinMappingBridge p q)
    (cut : ⦋n + 2⦌ ⟶ ⦋1⦌)
    (hcut : Λ[n + 2, i].ι ≫ SSet.stdSimplex.map cut = f ≫ joinMappingBridgeProjection p q)
    (hc0 : cut.toOrderHom 0 = 0) (hc1 : cut.toOrderHom (Fin.last (n + 2)) = 1)
    (hci : cut.toOrderHom i = 0) :
    ∃ g : (Δ[n + 2] : SSet.{u}) ⟶ joinMappingBridge p q, Λ[n + 2, i].ι ≫ g = f := by
  obtain ⟨a, b, hab, hsplit⟩ := surjectiveCutSplit cut hc0 hc1
  let Q : (cutJoinDomain K L cut).Subcomplex :=
    ⨆ (u : Fin (n + 3)) (_ : u ≠ i),
      SSet.Subcomplex.range (cutJoinDomainMap K L (SimplexCategory.δ u) cut)
  have hQ_inner : SSet.innerAnodyneExtensions Q.ι :=
    innerAnodyneExtensions_cutJoinDomain_horn_union h0 hn cut hab hsplit hci
  let φ : ∀ (u : Fin (n + 3)) (hu : u ≠ i), cutJoinDomain K L (SimplexCategory.δ u ≫ cut) ⟶ C :=
    fun u hu ↦
      eqToHom (congrArg (cutJoinDomain K L)
        (joinMappingBridge_horn_cut_eq p q f cut hcut (SSet.horn.face i u hu)).symm) ≫
      (f.app (op ⦋n + 1⦌) (SSet.horn.face i u hu)).ext
  have hQ_mem : ∀ {d : SimplexCategoryᵒᵖ} (z : (Q : SSet.{u}).obj d),
      ∃ (u : Fin (n + 3)) (hu : u ≠ i) (x : (cutJoinDomain K L (SimplexCategory.δ u ≫ cut)).obj d),
        (cutJoinDomainMap K L (SimplexCategory.δ u) cut).app d x = z.val := by
    intro d z
    have hz : z.val ∈ (⨆ (u : Fin (n + 3)) (_ : u ≠ i),
        SSet.Subcomplex.range (cutJoinDomainMap K L (SimplexCategory.δ u) cut)).obj d := z.property
    simpa only [Subfunctor.iSup_obj, Set.mem_iUnion, Subfunctor.range_obj,
      Set.mem_range] using hz
  let ψ : (Q : SSet.{u}) ⟶ C :=
    { app := fun d ↦ ↾fun z ↦
        let h := hQ_mem z
        (φ h.choose h.choose_spec.choose).app d h.choose_spec.choose_spec.choose
      naturality := fun d₁ d₂ θ ↦ by
        apply ConcreteCategory.hom_ext
        intro z
        let h1 := hQ_mem z
        let h2 := hQ_mem ((Q : SSet.{u}).map θ z)
        let u1 := h1.choose
        let hu1 := h1.choose_spec.choose
        let x1 := h1.choose_spec.choose_spec.choose
        have hx1 : (cutJoinDomainMap K L (SimplexCategory.δ u1) cut).app d₁ x1 = z.val :=
          h1.choose_spec.choose_spec.choose_spec
        let u2 := h2.choose
        let hu2 := h2.choose_spec.choose
        let x2 := h2.choose_spec.choose_spec.choose
        have hx2 : (cutJoinDomainMap K L (SimplexCategory.δ u2) cut).app d₂ x2 =
            ((Q : SSet.{u}).map θ z).val :=
          h2.choose_spec.choose_spec.choose_spec
        have hnat_map : (cutJoinDomainMap K L (SimplexCategory.δ u1) cut).app d₂
            ((cutJoinDomain K L (SimplexCategory.δ u1 ≫ cut)).map θ x1) =
            (cutJoinDomainMap K L (SimplexCategory.δ u2) cut).app d₂ x2 := by
          have h1' := (cutJoinDomainMap K L (SimplexCategory.δ u1) cut).naturality_apply θ x1
          rw [h1', hx1, hx2]; rfl
        have hnat_φ := (φ u1 hu1).naturality_apply θ x1
        exact (face_glue_agree p q f cut hcut hu2 hu1 hnat_map.symm).trans hnat_φ }
  have hψ_face : ∀ (u : Fin (n + 3)) (hu : u ≠ i),
      Q.lift (cutJoinDomainMap K L (SimplexCategory.δ u) cut)
        (le_iSup₂_of_le u hu le_rfl) ≫ ψ = φ u hu := by
    intro u hu
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro x
    let z : (Q : SSet.{u}).obj d :=
      (Q.lift (cutJoinDomainMap K L (SimplexCategory.δ u) cut)
        (le_iSup₂_of_le u hu le_rfl)).app d x
    let h := hQ_mem z
    exact face_glue_agree p q f cut hcut h.choose_spec.choose hu h.choose_spec.choose_spec.choose_spec
  have hLift : HasLiftingProperty Q.ι (terminal.from C) :=
    hQ_inner (terminal.from C) (SSet.mem_innerFibrations (terminal.from C))
  have sq : CommSq ψ Q.ι (terminal.from C) (terminal.from _) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  obtain ⟨⟨ext, hext, _⟩⟩ := hLift.sq_hasLift sq
  have hext_face : ∀ (u : Fin (n + 3)) (hu : u ≠ i),
      cutJoinDomainMap K L (SimplexCategory.δ u) cut ≫ ext = φ u hu := by
    intro u hu
    have hfac : Q.lift (cutJoinDomainMap K L (SimplexCategory.δ u) cut)
        (le_iSup₂_of_le u hu le_rfl) ≫ Q.ι = cutJoinDomainMap K L (SimplexCategory.δ u) cut :=
      SSet.Subcomplex.lift_ι _ _
    rw [← hfac, Category.assoc, hext, hψ_face u hu]
  have hleft : simplicialJoinInl (K ⊗ (cutLeftFiber.{u} cut : SSet.{u}))
      (L ⊗ (cutRightFiber.{u} cut : SSet.{u})) ≫ ext = fst K _ ≫ p := by
    let uLast : Fin (n + 3) := Fin.last (n + 2)
    have huLast : uLast ≠ i := ne_of_gt hn
    have : Epi (cutLeftFiberMap.{u} (SimplexCategory.δ uLast) cut) := by
      apply (NatTrans.epi_iff_epi_app _).2
      intro d
      rw [epi_iff_surjective]
      intro x
      rw [← Set.mem_range, cutLeftFiberMap_δ_mem_range]
      rintro ⟨t, ht⟩
      have h0' := x.property t
      change cut.toOrderHom _ = 0 at h0'
      rw [ht] at h0'
      exact (by decide : (1 : Fin 2) ≠ 0) (hc1.symm.trans h0')
    have : Epi (K ◁ cutLeftFiberMap.{u} (SimplexCategory.δ uLast) cut) :=
      epi_whiskerLeft_sset K _
    apply (cancel_epi (K ◁ cutLeftFiberMap.{u} (SimplexCategory.δ uLast) cut)).1
    have hinl : (K ◁ cutLeftFiberMap.{u} (SimplexCategory.δ uLast) cut) ≫
        simplicialJoinInl (K ⊗ (cutLeftFiber.{u} cut : SSet.{u}))
          (L ⊗ (cutRightFiber.{u} cut : SSet.{u})) =
        simplicialJoinInl (K ⊗ (cutLeftFiber.{u} (SimplexCategory.δ uLast ≫ cut) : SSet.{u}))
          (L ⊗ (cutRightFiber.{u} (SimplexCategory.δ uLast ≫ cut) : SSet.{u})) ≫
          cutJoinDomainMap K L (SimplexCategory.δ uLast) cut :=
      (simplicialJoinInl_naturality (K ◁ cutLeftFiberMap.{u} (SimplexCategory.δ uLast) cut)
        (L ◁ cutRightFiberMap.{u} (SimplexCategory.δ uLast) cut)).symm
    rw [← Category.assoc, hinl, Category.assoc, hext_face uLast huLast]
    dsimp only [φ]
    have hInlEq : ∀ {m : SimplexCategory} {c : m ⟶ ⦋1⦌}
        (s : JoinMappingBridgeSimplex p q m) (hs : s.cut = c),
        simplicialJoinInl (K ⊗ (cutLeftFiber.{u} c : SSet.{u}))
            (L ⊗ (cutRightFiber.{u} c : SSet.{u})) ≫
          eqToHom (congrArg (cutJoinDomain K L) hs.symm) ≫ s.ext =
          fst K _ ≫ p := by
      intro m c s hs
      subst hs
      rw [eqToHom_refl, Category.id_comp]
      exact s.left_eq
    have hL := hInlEq (c := SimplexCategory.δ uLast ≫ cut)
      (f.app (op ⦋n + 1⦌) (SSet.horn.face i uLast huLast))
      (joinMappingBridge_horn_cut_eq p q f cut hcut (SSet.horn.face i uLast huLast))
    rw [hL, CartesianMonoidalCategory.whiskerLeft_fst_assoc]
  have hright : simplicialJoinInr (K ⊗ (cutLeftFiber.{u} cut : SSet.{u}))
      (L ⊗ (cutRightFiber.{u} cut : SSet.{u})) ≫ ext = fst L _ ≫ q := by
    have hu0 : (0 : Fin (n + 3)) ≠ i := ne_of_lt h0
    have : Epi (cutRightFiberMap.{u} (SimplexCategory.δ 0) cut) := by
      apply (NatTrans.epi_iff_epi_app _).2
      intro d
      rw [epi_iff_surjective]
      intro y
      rw [← Set.mem_range, cutRightFiberMap_δ_mem_range]
      rintro ⟨t, ht⟩
      have h1' := y.property t
      change cut.toOrderHom _ = 1 at h1'
      rw [ht] at h1'
      exact (by decide : (1 : Fin 2) ≠ 0) (h1'.symm.trans hc0)
    have : Epi (L ◁ cutRightFiberMap.{u} (SimplexCategory.δ 0) cut) :=
      epi_whiskerLeft_sset L _
    apply (cancel_epi (L ◁ cutRightFiberMap.{u} (SimplexCategory.δ 0) cut)).1
    have hinr : (L ◁ cutRightFiberMap.{u} (SimplexCategory.δ 0) cut) ≫
        simplicialJoinInr (K ⊗ (cutLeftFiber.{u} cut : SSet.{u}))
          (L ⊗ (cutRightFiber.{u} cut : SSet.{u})) =
        simplicialJoinInr (K ⊗ (cutLeftFiber.{u} (SimplexCategory.δ 0 ≫ cut) : SSet.{u}))
          (L ⊗ (cutRightFiber.{u} (SimplexCategory.δ 0 ≫ cut) : SSet.{u})) ≫
          cutJoinDomainMap K L (SimplexCategory.δ 0) cut :=
      (simplicialJoinInr_naturality (K ◁ cutLeftFiberMap.{u} (SimplexCategory.δ 0) cut)
        (L ◁ cutRightFiberMap.{u} (SimplexCategory.δ 0) cut)).symm
    rw [← Category.assoc, hinr, Category.assoc, hext_face 0 hu0]
    dsimp only [φ]
    have hInrEq : ∀ {m : SimplexCategory} {c : m ⟶ ⦋1⦌}
        (s : JoinMappingBridgeSimplex p q m) (hs : s.cut = c),
        simplicialJoinInr (K ⊗ (cutLeftFiber.{u} c : SSet.{u}))
            (L ⊗ (cutRightFiber.{u} c : SSet.{u})) ≫
          eqToHom (congrArg (cutJoinDomain K L) hs.symm) ≫ s.ext =
          fst L _ ≫ q := by
      intro m c s hs
      subst hs
      rw [eqToHom_refl, Category.id_comp]
      exact s.right_eq
    have hR := hInrEq (c := SimplexCategory.δ 0 ≫ cut)
      (f.app (op ⦋n + 1⦌) (SSet.horn.face i 0 hu0))
      (joinMappingBridge_horn_cut_eq p q f cut hcut (SSet.horn.face i 0 hu0))
    rw [hR, CartesianMonoidalCategory.whiskerLeft_fst_assoc]
  let s : (joinMappingBridge p q) _⦋n + 2⦌ :=
    JoinMappingBridgeSimplex.mkOfExt p q cut ext hleft hright
  refine ⟨SSet.yonedaEquiv.symm s, ?_⟩
  apply SSet.horn.hom_ext
  intro u hu
  have hLHS : (Λ[n + 2, i].ι ≫ SSet.yonedaEquiv.symm s).app (op ⦋n + 1⦌) (SSet.horn.face i u hu) =
      JoinMappingBridgeSimplex.restrict p q (SimplexCategory.δ u) s := by
    have hι : SSet.horn.ι i u hu ≫ Λ[n + 2, i].ι = SSet.stdSimplex.δ u := SSet.horn.ι_ι i u hu
    have hy := congrArg SSet.yonedaEquiv (congrArg (· ≫ SSet.yonedaEquiv.symm s) hι)
    rw [Category.assoc, SSet.yonedaEquiv_comp, SSet.horn.yonedaEquiv_ι] at hy
    rw [hy]
    exact yonedaEquiv_stdSimplex_map_comp (SimplexCategory.δ u) s
  rw [hLHS]
  have hcut_u := joinMappingBridge_horn_cut_eq p q f cut hcut (SSet.horn.face i u hu)
  refine JoinMappingBridgeSimplex.ext_eq p q
    ((JoinMappingBridgeSimplex.restrict_cut p q (SimplexCategory.δ u) s).trans
      ((congrArg (SimplexCategory.δ u ≫ ·) (JoinMappingBridgeSimplex.mkOfExt_cut p q cut ext hleft hright)).trans
        hcut_u.symm)) ?_
  have hre : (JoinMappingBridgeSimplex.restrict p q (SimplexCategory.δ u) s).ext =
      cutJoinDomainMap K L (SimplexCategory.δ u) cut ≫ ext :=
    JoinMappingBridgeSimplex.restrict_ext p q (SimplexCategory.δ u) s
  rw [hre, hext_face u hu]
  rfl

/-- **HTT Remark 4.1.1.6 (quasicategory property of the bridge `D`)**:
if `C` is a quasicategory, then `D = joinMappingBridge p q` is a quasicategory. -/
theorem quasicategory_joinMappingBridge [C.Quasicategory] :
    (joinMappingBridge p q).Quasicategory := by
  rw [quasicategory_iff_innerHornFilling]
  intro m i h0 hn f
  have hm : 2 ≤ m := by
    have h1 : 0 < i.val := h0
    have h2 : i.val < m := hn
    omega
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  obtain ⟨cut, hcut⟩ := horn_cut_exists h0 hn (f ≫ joinMappingBridgeProjection p q)
  by_cases hc1 : cut.toOrderHom (Fin.last (n + 2)) = 0
  · have hcz : ∀ j, cut.toOrderHom j = 0 := fun j ↦
      le_antisymm (hc1 ▸ cut.toOrderHom.monotone (Fin.le_last j)) (Fin.zero_le _)
    refine ⟨SSet.yonedaEquiv.symm (joinMappingBridgeZeroSimplex p q cut hcz), ?_⟩
    apply SSet.hom_ext
    rintro ⟨d⟩
    apply ConcreteCategory.hom_ext
    intro s
    have h1 : (f.app (op d) s).cut = SSet.stdSimplex.objEquiv s.val ≫ cut :=
      joinMappingBridge_horn_cut_eq p q f cut hcut s
    have h2 : ((Λ[n + 2, i].ι ≫
        SSet.yonedaEquiv.symm (joinMappingBridgeZeroSimplex p q cut hcz)).app (op d) s).cut =
        SSet.stdSimplex.objEquiv s.val ≫ cut := rfl
    exact joinMappingBridge_eq_of_cut_zero p q (h2.trans h1.symm)
      (fun t ↦ hcz ((SSet.stdSimplex.objEquiv s.val).toOrderHom t))
  · have hclast : cut.toOrderHom (Fin.last (n + 2)) = 1 := fin2_eq_one_of_ne_zero hc1
    by_cases hc0 : cut.toOrderHom 0 = 1
    · have hco : ∀ j, cut.toOrderHom j = 1 := fun j ↦
        le_antisymm (Fin.le_last _) (hc0 ▸ cut.toOrderHom.monotone (Fin.zero_le j))
      refine ⟨SSet.yonedaEquiv.symm (joinMappingBridgeOneSimplex p q cut hco), ?_⟩
      apply SSet.hom_ext
      rintro ⟨d⟩
      apply ConcreteCategory.hom_ext
      intro s
      have h1 : (f.app (op d) s).cut = SSet.stdSimplex.objEquiv s.val ≫ cut :=
        joinMappingBridge_horn_cut_eq p q f cut hcut s
      have h2 : ((Λ[n + 2, i].ι ≫
          SSet.yonedaEquiv.symm (joinMappingBridgeOneSimplex p q cut hco)).app (op d) s).cut =
          SSet.stdSimplex.objEquiv s.val ≫ cut := rfl
      exact joinMappingBridge_eq_of_cut_one p q (h2.trans h1.symm)
        (fun t ↦ hco ((SSet.stdSimplex.objEquiv s.val).toOrderHom t))
    · have hcz0 : cut.toOrderHom 0 = 0 := fin2_eq_zero_of_ne_one hc0
      by_cases hci : cut.toOrderHom i = 0
      · exact innerHornFilling_surjective_zero p q h0 hn f cut hcut hcz0 hclast hci
      · have hci1 : cut.toOrderHom i = 1 := fin2_eq_one_of_ne_zero hci
        let : (C.op).Quasicategory := quasicategory_op
        let eHorn := opHornIso.{u} (n + 2) i
        let fOp : (Λ[n + 2, i.rev] : SSet.{u}) ⟶
            joinMappingBridge (SSet.opFunctor.map q) (SSet.opFunctor.map p) :=
          eHorn.inv.left ≫ SSet.opFunctor.map f ≫ (joinMappingBridgeOpIso p q).hom
        have h0' : 0 < i.rev := by
          rw [← Fin.rev_last, Fin.rev_lt_rev]; exact hn
        have hn' : i.rev < Fin.last (n + 2) := by
          rw [← Fin.rev_zero, Fin.rev_lt_rev]; exact h0
        have hcutOp : Λ[n + 2, i.rev].ι ≫ SSet.stdSimplex.map (cutRev cut) =
            fOp ≫ joinMappingBridgeProjection (SSet.opFunctor.map q) (SSet.opFunctor.map p) := by
          have h1 : (joinMappingBridgeOpIso p q).hom ≫
              joinMappingBridgeProjection (SSet.opFunctor.map q) (SSet.opFunctor.map p) =
              SSet.opFunctor.map (joinMappingBridgeProjection p q) ≫
                (SSet.stdSimplex.opIso ⦋1⦌).hom := by
            apply SSet.hom_ext
            rintro ⟨k⟩
            apply ConcreteCategory.hom_ext
            intro x
            apply SSet.stdSimplex.objEquiv.injective
            ext t
            change ((cutRev (SSet.opObjEquiv x).cut).toOrderHom t).val = _
            rw [cutRev_apply]
            rfl
          have hw : eHorn.inv.left ≫ SSet.opFunctor.map Λ[n + 2, i].ι =
              Λ[n + 2, i.rev].ι ≫ (SSet.stdSimplex.opIso ⦋n + 2⦌).inv :=
            eHorn.inv.w.symm
          have h2 : fOp ≫ joinMappingBridgeProjection (SSet.opFunctor.map q) (SSet.opFunctor.map p) =
              Λ[n + 2, i.rev].ι ≫ (SSet.stdSimplex.opIso ⦋n + 2⦌).inv ≫
                SSet.opFunctor.map (SSet.stdSimplex.map cut) ≫ (SSet.stdSimplex.opIso ⦋1⦌).hom := by
            dsimp only [fOp]
            rw [Category.assoc, Category.assoc, h1, ← Category.assoc (SSet.opFunctor.map f),
              ← Functor.map_comp, ← hcut, Functor.map_comp, ← Category.assoc,
              ← Category.assoc eHorn.inv.left, hw, Category.assoc, Category.assoc]
          have h3 : (SSet.stdSimplex.opIso ⦋n + 2⦌).inv ≫
              SSet.opFunctor.map (SSet.stdSimplex.map cut) ≫ (SSet.stdSimplex.opIso ⦋1⦌).hom =
              SSet.stdSimplex.map (cutRev cut) := by
            have hnat := stdSimplex_opIso_inv_naturality.{u} (SimplexCategory.rev.map cut)
            rw [SimplexCategory.rev_map_rev_map] at hnat
            have hrev : SimplexCategory.rev.map cut = cutRev cut := by
              ext t
              rw [cutRev_apply]
              rfl
            rw [hrev] at hnat
            change SSet.stdSimplex.map (cutRev cut) ≫ (SSet.stdSimplex.opIso ⦋1⦌).inv =
              (SSet.stdSimplex.opIso ⦋n + 2⦌).inv ≫
                SSet.opFunctor.map (SSet.stdSimplex.map cut) at hnat
            rw [← Category.assoc, ← hnat, Category.assoc, Iso.inv_hom_id, Category.comp_id]
          rw [h2, h3]
        have hcr0 : (cutRev cut).toOrderHom 0 = 0 := by
          rw [cutRev_apply, Fin.rev_zero, hclast]; rfl
        have hcr1 : (cutRev cut).toOrderHom (Fin.last (n + 2)) = 1 := by
          rw [cutRev_apply, Fin.rev_last, hcz0]; rfl
        have hcri : (cutRev cut).toOrderHom i.rev = 0 := by
          rw [cutRev_apply, Fin.rev_rev, hci1]; rfl
        obtain ⟨gOp, hgOp⟩ := innerHornFilling_surjective_zero
          (SSet.opFunctor.map q) (SSet.opFunctor.map p) h0' hn' fOp (cutRev cut) hcutOp
          hcr0 hcr1 hcri
        let g' : SSet.opEquivalence.functor.obj (Δ[n + 2] : SSet.{u}) ⟶
            SSet.opEquivalence.functor.obj (joinMappingBridge p q) :=
          (SSet.stdSimplex.opIso ⦋n + 2⦌).hom ≫ gOp ≫ (joinMappingBridgeOpIso p q).inv
        refine ⟨SSet.opEquivalence.fullyFaithfulFunctor.preimage g', ?_⟩
        apply SSet.opEquivalence.fullyFaithfulFunctor.map_injective
        rw [Functor.map_comp, SSet.opEquivalence.fullyFaithfulFunctor.map_preimage]
        have hfac : SSet.opFunctor.map Λ[n + 2, i].ι ≫ (SSet.stdSimplex.opIso ⦋n + 2⦌).hom =
            eHorn.hom.left ≫ Λ[n + 2, i.rev].ι := eHorn.hom.w.symm
        change SSet.opFunctor.map Λ[n + 2, i].ι ≫
            (SSet.stdSimplex.opIso ⦋n + 2⦌).hom ≫ gOp ≫ (joinMappingBridgeOpIso p q).inv =
          SSet.opFunctor.map f
        rw [← Category.assoc, hfac, Category.assoc, ← Category.assoc Λ[n + 2, i.rev].ι, hgOp]
        dsimp only [fOp]
        have heinv : eHorn.hom.left ≫ eHorn.inv.left = 𝟙 _ := congrArg CommaMorphism.left eHorn.hom_inv_id
        rw [← Category.assoc, ← Category.assoc, heinv]
        change (𝟙 _ ≫ SSet.opFunctor.map f ≫ (joinMappingBridgeOpIso p q).hom) ≫
          (joinMappingBridgeOpIso p q).inv = SSet.opFunctor.map f
        rw [Category.id_comp, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end QuasicategoryBridge

end

end HigherToposTheory
