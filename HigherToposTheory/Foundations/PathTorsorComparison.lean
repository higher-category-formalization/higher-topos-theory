module

public import HigherToposTheory.Foundations.TorsorGroupComparison
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison

/-!
# The action of loops on paths and the group of loops

This file is the formal part of the comparison of the group `π₁` with the group `ΩX` which is given
by the Čech nerve of a point `v` of `X`. In the application `H` is the homotopy category of the
slice over `X`, `B` is the homotopy category of the ambient quasicategory, `p` is the projection,
`W` is the object `X^{S¹}` of free loops, and `E` takes an object over `X` to its fibre over `v`.

A morphism `a : d ⟶ W` is a loop at each point of `d`, and `ρ a` is the endomorphism of `d` given by
these loops. The simplicial object `U` has `U₁ = v × v`, the paths from `v` to `v`. The loops act
simply transitively on the morphisms `d ⟶ v`, which are the paths from `d` to `v`, and this
identifies `E W` with the source of `U₁` as groups.

- `exists_iso_isMonHom_of_loop_action`: the comparison, if a left adjoint of `E` is given.
- `exists_iso_isMonHom_of_loop_action'`: the comparison, if `E w` is given as the source of a
  product `v × w`; the left adjoint is constructed.
- `exists_iso_mul_faces_of_loop_action`: the multiplication of `E W` is given by the faces, without a
  group structure on `U₁`.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

universe v v' u u'

namespace HigherToposTheory

variable {B : Type u} [Category.{v} B] [CartesianMonoidalCategory B]
  {H : Type u'} [Category.{v'} H] [CartesianMonoidalCategory H]

/-- The bijection of an adjunction is multiplicative on the maps to a monoid object. -/
theorem homEquiv_symm_mul {L : B ⥤ H} {E : H ⥤ B} [E.Monoidal] (adj : L ⊣ E) {W : H} [MonObj W]
    {T : B} (a b : T ⟶ E.obj W) : letI := E.monObjObj W
    (adj.homEquiv T W).symm (a * b) = (adj.homEquiv T W).symm a * (adj.homEquiv T W).symm b := by
  let _ := E.monObjObj W
  apply (adj.homEquiv T W).injective
  rw [Equiv.apply_symm_apply, adj.homEquiv_unit, Functor.map_mul, MonObj.comp_mul,
    ← adj.homEquiv_unit, ← adj.homEquiv_unit, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- **The group of loops and the Čech nerve.** Let `W` be a group object of `H` with an action `ρ`
on all objects which is trivial after `p`, is natural, is simply transitive on the morphisms to `v`,
and is transitive on the morphisms with a given image under `p`. Let `U₁` be the product `v × v` in
`H`, let `d₀ d₁ d₂ : U₂ ⟶ U₁` be the faces of the Čech nerve, and let `N` be a group structure on
`p U₁` with `d₁ = d₀ * d₂`. Let `L ⊣ E` be an adjunction, where `L` is a section of `p` with values
over `v`. Then the group `E W` is isomorphic to `N`. -/
theorem exists_iso_isMonHom_of_loop_action (p : H ⥤ B) (L : B ⥤ H) (ε : L ⋙ p ≅ 𝟭 B)
    {E : H ⥤ B} [E.Monoidal] (adj : L ⊣ E) {W v : H} [GrpObj W] (o : ∀ T, L.obj T ⟶ v)
    (ho : ∀ {T T'} (f : T' ⟶ T), L.map f ≫ o T = o T')
    (ρ : ∀ {d : H}, (d ⟶ W) → (d ⟶ d))
    (hρ_mul : ∀ {d} (a b : d ⟶ W), ρ (a * b) = ρ a ≫ ρ b)
    (hρ_one : ∀ d : H, ρ (1 : d ⟶ W) = 𝟙 d)
    (hρ_map : ∀ {d} (a : d ⟶ W), p.map (ρ a) = 𝟙 _)
    (hρ_comp : ∀ {d d'} (f : d' ⟶ d) (a : d ⟶ W), ρ (f ≫ a) ≫ f = f ≫ ρ a)
    (hρ_bij : ∀ {d} (o : d ⟶ v), Function.Bijective fun a : d ⟶ W ↦ ρ a ≫ o)
    (hρ_eq : ∀ {d y} (h h' : d ⟶ y), p.map h = p.map h' → ∃ a : d ⟶ W, h' = ρ a ≫ h)
    (hlift : ∀ {d y : H} (_ : d ⟶ v) (_ : y ⟶ v) (h : p.obj d ⟶ p.obj y), ∃ h', p.map h' = h)
    {U₁ U₂ : H} {p₀ p₁ : U₁ ⟶ v} (hU₁ : IsLimit (BinaryFan.mk p₀ p₁)) {d₀ d₁ d₂ : U₂ ⟶ U₁}
    (h₀ : d₁ ≫ p₀ = d₂ ≫ p₀) (h₁ : d₁ ≫ p₁ = d₀ ≫ p₁)
    (hU₂ : ∀ {d : H} (a b : d ⟶ U₁), a ≫ p₁ = b ≫ p₀ → ∃ c : d ⟶ U₂, c ≫ d₂ = a ∧ c ≫ d₀ = b)
    {N : B} [GrpObj N] (i : p.obj U₁ ≅ N)
    (hi : (p.map d₀ ≫ i.hom) * (p.map d₂ ≫ i.hom) = p.map d₁ ≫ i.hom) :
    letI := E.monObjObj W
    ∃ e : E.obj W ≅ N, IsMonHom e.hom := by
  let _ := E.monObjObj W
  let pair {d : H} (f g : d ⟶ v) : d ⟶ U₁ := hU₁.lift (BinaryFan.mk f g)
  have pair₀ {d : H} (f g : d ⟶ v) : pair f g ≫ p₀ = f := hU₁.fac _ ⟨.left⟩
  have pair₁ {d : H} (f g : d ⟶ v) : pair f g ≫ p₁ = g := hU₁.fac _ ⟨.right⟩
  have pair_ext {d : H} {a b : d ⟶ U₁} (h : a ≫ p₀ = b ≫ p₀) (h' : a ≫ p₁ = b ≫ p₁) : a = b :=
    BinaryFan.IsLimit.hom_ext hU₁ h h'
  have comp_pair {d d' : H} (k : d' ⟶ d) (f g : d ⟶ v) :
      k ≫ pair f g = pair (k ≫ f) (k ≫ g) :=
    pair_ext (by rw [Category.assoc, pair₀, pair₀]) (by rw [Category.assoc, pair₁, pair₁])
  let δ {T : B} (f g : L.obj T ⟶ v) : T ⟶ N := ε.inv.app T ≫ p.map (pair f g) ≫ i.hom
  have hδ {T T' : B} (k : T' ⟶ T) (f g : L.obj T ⟶ v) :
      δ (L.map k ≫ f) (L.map k ≫ g) = k ≫ δ f g := by
    dsimp only [δ]
    rw [← comp_pair, p.map_comp, Category.assoc]
    exact (ε.inv.naturality_assoc k _).symm
  have hcoc {T : B} (f g h : L.obj T ⟶ v) : δ g h * δ f g = δ f h := by
    obtain ⟨c, hc₂, hc₀⟩ := hU₂ (pair f g) (pair g h) (by rw [pair₀, pair₁])
    have hc₁ : c ≫ d₁ = pair f h := pair_ext
      (by rw [Category.assoc, h₀, ← Category.assoc, hc₂, pair₀, pair₀])
      (by rw [Category.assoc, h₁, ← Category.assoc, hc₀, pair₁, pair₁])
    dsimp only [δ]
    rw [← hc₁, ← hc₂, ← hc₀, p.map_comp, p.map_comp, p.map_comp, Category.assoc, Category.assoc,
      Category.assoc, ← hi, MonObj.comp_mul, MonObj.comp_mul]
  have hinj {d : H} {a : d ⟶ W} (o : d ⟶ v) (h : ρ a ≫ o = o) : a = 1 :=
    (hρ_bij o).1 (by simp only [h, hρ_one, Category.id_comp])
  let r {T : B} (a : T ⟶ E.obj W) : L.obj T ⟶ L.obj T := ρ ((adj.homEquiv T W).symm a)
  obtain ⟨e, he, -⟩ := exists_iso_isMonHom_of_torsor (M := E.obj W) (N := N) L.obj o r
    (fun a b ↦ by simp only [r, homEquiv_symm_mul adj, hρ_mul]) (fun f ↦ δ (o _) f)
    (fun f ↦ by rw [← ho f, hδ])
    (fun {T T'} f a ↦ by
      rw [← hδ, ho, ← Category.assoc, ← hρ_comp, Category.assoc, ho]
      dsimp only [r]
      rw [adj.homEquiv_naturality_left_symm])
    (fun T ↦ by
      refine Function.Bijective.comp (g := fun f ↦ δ (o T) f) ⟨fun f g h ↦ ?_, fun h ↦ ?_⟩
        ((hρ_bij (o T)).comp (adj.homEquiv T W).symm.bijective)
      · have h' : p.map (pair (o T) f) = p.map (pair (o T) g) :=
          (cancel_mono i.hom).1 ((cancel_epi (ε.inv.app T)).1 h)
        obtain ⟨a, ha⟩ := hρ_eq _ _ h'
        have h₀ := congrArg (· ≫ p₀) ha
        simp only [Category.assoc, pair₀] at h₀
        obtain rfl := hinj _ h₀.symm
        rw [hρ_one, Category.id_comp] at ha
        rw [← pair₁ (o T) f, ← ha, pair₁]
      · obtain ⟨k, hk⟩ := hlift (o T) p₀ (ε.hom.app T ≫ h ≫ i.inv)
        obtain ⟨a, ha⟩ := (hρ_bij (k ≫ p₀)).2 (o T)
        refine ⟨ρ a ≫ k ≫ p₁, ?_⟩
        have : pair (o T) (ρ a ≫ k ≫ p₁) = ρ a ≫ k :=
          pair_ext (by rw [pair₀, Category.assoc]; exact ha.symm) (by rw [pair₁, Category.assoc])
        dsimp only [δ]
        rw [this, p.map_comp, hρ_map, Category.id_comp, hk]
        simp)
    (fun f g ↦ δ f g)
    (fun a f g ↦ by
      dsimp only [δ]
      rw [← comp_pair, p.map_comp, hρ_map, Category.id_comp])
    (fun f g ↦ hcoc _ f g)
  exact ⟨e, he⟩

/-- **The left adjoint of the fibre functor.** Let `E w` be naturally the source of a product `D w`
of `v` and `w` in `H`, and let every object of `B` be the image under `p` of an object with a
morphism to `v`. In the presence of the action `ρ` the functor `E` has a left adjoint `L`, a section
of `p` with values over `v`. -/
theorem exists_adjunction_of_loop_action (p : H ⥤ B)
    {E : H ⥤ B} {W v : H} [GrpObj W]
    (D : H ⥤ H) (κ : D ⟶ 𝟭 H) (π : ∀ w, D.obj w ⟶ v)
    (hπ : ∀ {w w'} (f : w ⟶ w'), D.map f ≫ π w' = π w)
    (hD : ∀ w, Nonempty (IsLimit (BinaryFan.mk (π w) (κ.app w)))) (m : D ⋙ p ≅ E)
    (hsurj : ∀ T : B, ∃ d : H, Nonempty (d ⟶ v) ∧ Nonempty (p.obj d ≅ T))
    (ρ : ∀ {d : H}, (d ⟶ W) → (d ⟶ d))
    (hρ_mul : ∀ {d} (a b : d ⟶ W), ρ (a * b) = ρ a ≫ ρ b)
    (hρ_one : ∀ d : H, ρ (1 : d ⟶ W) = 𝟙 d)
    (hρ_map : ∀ {d} (a : d ⟶ W), p.map (ρ a) = 𝟙 _)
    (hρ_comp : ∀ {d d'} (f : d' ⟶ d) (a : d ⟶ W), ρ (f ≫ a) ≫ f = f ≫ ρ a)
    (hρ_bij : ∀ {d} (o : d ⟶ v), Function.Bijective fun a : d ⟶ W ↦ ρ a ≫ o)
    (hρ_eq : ∀ {d y} (h h' : d ⟶ y), p.map h = p.map h' → ∃ a : d ⟶ W, h' = ρ a ≫ h)
    (hlift : ∀ {d y : H} (_ : d ⟶ v) (_ : y ⟶ v) (h : p.obj d ⟶ p.obj y), ∃ h', p.map h' = h) :
    ∃ (L : B ⥤ H) (_ : L ⋙ p ≅ 𝟭 B) (_ : L ⊣ E) (o : ∀ T, L.obj T ⟶ v),
      ∀ {T T' : B} (f : T' ⟶ T), L.map f ≫ o T = o T' := by
  have hex {d y : H} (o : d ⟶ v) (o' : y ⟶ v) (h : p.obj d ⟶ p.obj y) :
      ∃ k : d ⟶ y, p.map k = h ∧ k ≫ o' = o := by
    obtain ⟨k, hk⟩ := hlift o o' h
    obtain ⟨a, ha⟩ := (hρ_bij (k ≫ o')).2 o
    exact ⟨ρ a ≫ k, by rw [p.map_comp, hρ_map, Category.id_comp, hk],
      by rw [Category.assoc]; exact ha⟩
  have huniq {d y : H} (o' : y ⟶ v) {k k' : d ⟶ y} (h : p.map k = p.map k')
      (h' : k ≫ o' = k' ≫ o') : k = k' := by
    obtain ⟨a, ha⟩ := hρ_eq _ _ h
    have ha' : ρ a ≫ k ≫ o' = ρ (1 : d ⟶ W) ≫ k ≫ o' := by
      rw [hρ_one, Category.id_comp, ← Category.assoc, ← ha, ← h']
    obtain rfl := (hρ_bij (k ≫ o')).1 ha'
    rw [ha, hρ_one, Category.id_comp]
  choose d hd hε using hsurj
  let o (T) : d T ⟶ v := (hd T).some
  let ε (T) : p.obj (d T) ≅ T := (hε T).some
  choose lift hlift₁ hlift₂ using @hex
  let L : B ⥤ H :=
    { obj := d
      map {T T'} f := lift (o T) (o T') ((ε T).hom ≫ f ≫ (ε T').inv)
      map_id T := huniq (o T) (by rw [hlift₁]; simp) (by rw [hlift₂]; simp)
      map_comp {T T' T''} f g := huniq (o T'')
        (by rw [p.map_comp, hlift₁, hlift₁, hlift₁]; simp)
        ((hlift₂ _ _ _).trans (by
          rw [Category.assoc]
          exact ((congrArg (lift _ _ _ ≫ ·) (hlift₂ _ _ _)).trans (hlift₂ _ _ _)).symm)) }
  have hL {T T'} (f : T ⟶ T') : p.map (L.map f) = (ε T).hom ≫ f ≫ (ε T').inv := hlift₁ _ _ _
  have hLo {T T'} (f : T ⟶ T') : L.map f ≫ o T' = o T := hlift₂ _ _ _
  let pair {w y : H} (f : y ⟶ v) (g : y ⟶ w) : y ⟶ D.obj w := (hD w).some.lift (BinaryFan.mk f g)
  have pair₀ {w y : H} (f : y ⟶ v) (g : y ⟶ w) : pair f g ≫ π w = f :=
    (hD w).some.fac _ ⟨.left⟩
  have pair₁ {w y : H} (f : y ⟶ v) (g : y ⟶ w) : pair f g ≫ κ.app w = g :=
    (hD w).some.fac _ ⟨.right⟩
  have pair_ext {w y : H} {a b : y ⟶ D.obj w} (h : a ≫ π w = b ≫ π w)
      (h' : a ≫ κ.app w = b ≫ κ.app w) : a = b :=
    BinaryFan.IsLimit.hom_ext (hD w).some h h'
  let β (T : B) (w : H) : (d T ⟶ w) → (T ⟶ E.obj w) := fun k ↦
    (ε T).inv ≫ p.map (pair (o T) k) ≫ m.hom.app w
  have hβ (T : B) (w : H) : Function.Bijective (β T w) := by
    constructor
    · intro k k' h
      have h' : p.map (pair (o T) k) = p.map (pair (o T) k') :=
        (cancel_mono (m.hom.app w)).1 ((cancel_epi (ε T).inv).1 h)
      have := huniq (π w) h' (by rw [pair₀, pair₀])
      rw [← pair₁ (o T) k, this, pair₁]
    · intro h
      let k := lift (o T) (π w) ((ε T).hom ≫ h ≫ m.inv.app w)
      refine ⟨k ≫ κ.app w, ?_⟩
      have hk : pair (o T) (k ≫ κ.app w) = k :=
        pair_ext ((pair₀ _ _).trans (hlift₂ _ _ _).symm) (pair₁ _ _)
      dsimp only [β]
      rw [hk, hlift₁]
      simp
  let adj : L ⊣ E := Adjunction.mkOfHomEquiv
    { homEquiv T w := Equiv.ofBijective _ (hβ T w)
      homEquiv_naturality_left_symm {T T' w} f g := by
        rw [Equiv.symm_apply_eq]
        obtain ⟨g, rfl⟩ := (hβ T' w).2 g
        change f ≫ β T' w g = β T w (L.map f ≫ (Equiv.ofBijective _ (hβ T' w)).symm _)
        rw [Equiv.ofBijective_symm_apply_apply]
        have : pair (o T) (L.map f ≫ g) = L.map f ≫ pair (o T') g :=
          pair_ext (by rw [pair₀, Category.assoc, pair₀, hLo])
            (by rw [pair₁, Category.assoc, pair₁])
        dsimp only [β]
        rw [this, p.map_comp, hL]
        simp
      homEquiv_naturality_right {T w w'} f g := by
        change β T w' (f ≫ g) = β T w f ≫ E.map g
        have : pair (o T) (f ≫ g) = pair (o T) f ≫ D.map g :=
          pair_ext (by rw [pair₀, Category.assoc, hπ, pair₀])
            (by rw [pair₁, Category.assoc, κ.naturality, ← Category.assoc, pair₁]; rfl)
        dsimp only [β]
        rw [this, p.map_comp]
        have := m.hom.naturality g
        dsimp at this
        simp [this] }
  exact ⟨L, NatIso.ofComponents ε fun f ↦ by simp [hL], adj, o, fun f ↦ hLo f⟩

/-- **The group of loops and the Čech nerve, second form.** In place of the left adjoint of `E` it
is assumed that `E w` is naturally the source of a product `D w` of `v` and `w` in `H`, and that
every object of `B` is the image under `p` of an object with a morphism to `v`. -/
theorem exists_iso_isMonHom_of_loop_action' (p : H ⥤ B)
    {E : H ⥤ B} [E.Monoidal] {W v : H} [GrpObj W]
    (D : H ⥤ H) (κ : D ⟶ 𝟭 H) (π : ∀ w, D.obj w ⟶ v)
    (hπ : ∀ {w w'} (f : w ⟶ w'), D.map f ≫ π w' = π w)
    (hD : ∀ w, Nonempty (IsLimit (BinaryFan.mk (π w) (κ.app w)))) (m : D ⋙ p ≅ E)
    (hsurj : ∀ T : B, ∃ d : H, Nonempty (d ⟶ v) ∧ Nonempty (p.obj d ≅ T))
    (ρ : ∀ {d : H}, (d ⟶ W) → (d ⟶ d))
    (hρ_mul : ∀ {d} (a b : d ⟶ W), ρ (a * b) = ρ a ≫ ρ b)
    (hρ_one : ∀ d : H, ρ (1 : d ⟶ W) = 𝟙 d)
    (hρ_map : ∀ {d} (a : d ⟶ W), p.map (ρ a) = 𝟙 _)
    (hρ_comp : ∀ {d d'} (f : d' ⟶ d) (a : d ⟶ W), ρ (f ≫ a) ≫ f = f ≫ ρ a)
    (hρ_bij : ∀ {d} (o : d ⟶ v), Function.Bijective fun a : d ⟶ W ↦ ρ a ≫ o)
    (hρ_eq : ∀ {d y} (h h' : d ⟶ y), p.map h = p.map h' → ∃ a : d ⟶ W, h' = ρ a ≫ h)
    (hlift : ∀ {d y : H} (_ : d ⟶ v) (_ : y ⟶ v) (h : p.obj d ⟶ p.obj y), ∃ h', p.map h' = h)
    {U₁ U₂ : H} {p₀ p₁ : U₁ ⟶ v} (hU₁ : IsLimit (BinaryFan.mk p₀ p₁)) {d₀ d₁ d₂ : U₂ ⟶ U₁}
    (h₀ : d₁ ≫ p₀ = d₂ ≫ p₀) (h₁ : d₁ ≫ p₁ = d₀ ≫ p₁)
    (hU₂ : ∀ {d : H} (a b : d ⟶ U₁), a ≫ p₁ = b ≫ p₀ → ∃ c : d ⟶ U₂, c ≫ d₂ = a ∧ c ≫ d₀ = b)
    {N : B} [GrpObj N] (i : p.obj U₁ ≅ N)
    (hi : (p.map d₀ ≫ i.hom) * (p.map d₂ ≫ i.hom) = p.map d₁ ≫ i.hom) :
    letI := E.monObjObj W
    ∃ e : E.obj W ≅ N, IsMonHom e.hom := by
  obtain ⟨L, ε, adj, o, ho⟩ := exists_adjunction_of_loop_action p D κ π hπ hD m hsurj ρ hρ_mul
    hρ_one hρ_map hρ_comp hρ_bij hρ_eq hlift
  exact exists_iso_isMonHom_of_loop_action p L ε adj o ho ρ hρ_mul hρ_one hρ_map hρ_comp hρ_bij hρ_eq
    hlift hU₁ h₀ h₁ hU₂ i hi

/-- **The group of loops and the Čech nerve, third form.** In the situation of
`exists_iso_isMonHom_of_loop_action'` no group structure on `p U₁` is given. There is an isomorphism
of `p U₁` with the group `E W` under which `d₁ = d₀ * d₂`. Moreover `p U₂` maps onto the pairs of
morphisms to `p U₁`. -/
theorem exists_iso_mul_faces_of_loop_action (p : H ⥤ B)
    {E : H ⥤ B} [E.Monoidal] {W v : H} [GrpObj W]
    (D : H ⥤ H) (κ : D ⟶ 𝟭 H) (π : ∀ w, D.obj w ⟶ v)
    (hπ : ∀ {w w'} (f : w ⟶ w'), D.map f ≫ π w' = π w)
    (hD : ∀ w, Nonempty (IsLimit (BinaryFan.mk (π w) (κ.app w)))) (m : D ⋙ p ≅ E)
    (hsurj : ∀ T : B, ∃ d : H, Nonempty (d ⟶ v) ∧ Nonempty (p.obj d ≅ T))
    (ρ : ∀ {d : H}, (d ⟶ W) → (d ⟶ d))
    (hρ_mul : ∀ {d} (a b : d ⟶ W), ρ (a * b) = ρ a ≫ ρ b)
    (hρ_one : ∀ d : H, ρ (1 : d ⟶ W) = 𝟙 d)
    (hρ_map : ∀ {d} (a : d ⟶ W), p.map (ρ a) = 𝟙 _)
    (hρ_comp : ∀ {d d'} (f : d' ⟶ d) (a : d ⟶ W), ρ (f ≫ a) ≫ f = f ≫ ρ a)
    (hρ_bij : ∀ {d} (o : d ⟶ v), Function.Bijective fun a : d ⟶ W ↦ ρ a ≫ o)
    (hρ_eq : ∀ {d y} (h h' : d ⟶ y), p.map h = p.map h' → ∃ a : d ⟶ W, h' = ρ a ≫ h)
    (hlift : ∀ {d y : H} (_ : d ⟶ v) (_ : y ⟶ v) (h : p.obj d ⟶ p.obj y), ∃ h', p.map h' = h)
    {U₁ U₂ : H} {p₀ p₁ : U₁ ⟶ v} (hU₁ : IsLimit (BinaryFan.mk p₀ p₁)) {d₀ d₁ d₂ : U₂ ⟶ U₁}
    (h₀ : d₁ ≫ p₀ = d₂ ≫ p₀) (h₁ : d₁ ≫ p₁ = d₀ ≫ p₁) (h₂ : d₂ ≫ p₁ = d₀ ≫ p₀)
    (hU₂ : ∀ {d : H} (a b : d ⟶ U₁), a ≫ p₁ = b ≫ p₀ → ∃ c : d ⟶ U₂, c ≫ d₂ = a ∧ c ≫ d₀ = b) :
    letI := E.monObjObj W
    (∃ i : p.obj U₁ ≅ E.obj W,
      (p.map d₀ ≫ i.hom) * (p.map d₂ ≫ i.hom) = p.map d₁ ≫ i.hom) ∧
    ∀ {T : B} (a b : T ⟶ p.obj U₁), ∃ c : T ⟶ p.obj U₂, c ≫ p.map d₂ = a ∧ c ≫ p.map d₀ = b := by
  obtain ⟨L, ε, adj, o, ho⟩ := exists_adjunction_of_loop_action p D κ π hπ hD m hsurj ρ hρ_mul
    hρ_one hρ_map hρ_comp hρ_bij hρ_eq hlift
  let _ : GrpObj (E.obj W) := E.grpObjObj
  let pair {d : H} (f g : d ⟶ v) : d ⟶ U₁ := hU₁.lift (BinaryFan.mk f g)
  have pair₀ {d : H} (f g : d ⟶ v) : pair f g ≫ p₀ = f := hU₁.fac _ ⟨.left⟩
  have pair₁ {d : H} (f g : d ⟶ v) : pair f g ≫ p₁ = g := hU₁.fac _ ⟨.right⟩
  have pair_ext {d : H} {a b : d ⟶ U₁} (h : a ≫ p₀ = b ≫ p₀) (h' : a ≫ p₁ = b ≫ p₁) : a = b :=
    BinaryFan.IsLimit.hom_ext hU₁ h h'
  have comp_pair {d d' : H} (k : d' ⟶ d) (f g : d ⟶ v) :
      k ≫ pair f g = pair (k ≫ f) (k ≫ g) :=
    pair_ext (by rw [Category.assoc, pair₀, pair₀]) (by rw [Category.assoc, pair₁, pair₁])
  let Ψ {T : B} (f g : L.obj T ⟶ v) : T ⟶ p.obj U₁ := ε.inv.app T ≫ p.map (pair f g)
  have hΨ {T T' : B} (k : T' ⟶ T) (f g : L.obj T ⟶ v) :
      Ψ (L.map k ≫ f) (L.map k ≫ g) = k ≫ Ψ f g := by
    dsimp only [Ψ]
    rw [← comp_pair, p.map_comp]
    exact (ε.inv.naturality_assoc k _).symm
  let r {T : B} (a : T ⟶ E.obj W) : L.obj T ⟶ L.obj T := ρ ((adj.homEquiv T W).symm a)
  have hr_mul {T : B} (a b : T ⟶ E.obj W) : r (a * b) = r a ≫ r b := by
    simp only [r, homEquiv_symm_mul adj, hρ_mul]
  have hr_nat {T T' : B} (k : T' ⟶ T) (a : T ⟶ E.obj W) :
      r (k ≫ a) ≫ L.map k = L.map k ≫ r a := by
    rw [← hρ_comp]
    dsimp only [r]
    rw [adj.homEquiv_naturality_left_symm]
  have hr_bij {T : B} (f : L.obj T ⟶ v) :
      Function.Bijective fun a : T ⟶ E.obj W ↦ r a ≫ f :=
    (hρ_bij f).comp (adj.homEquiv T W).symm.bijective
  have hr_one (T : B) : r (1 : T ⟶ E.obj W) = 𝟙 _ := by
    obtain ⟨a, ha⟩ := (hr_bij (o T)).2 (r (1 : T ⟶ E.obj W) ≫ o T)
    have h : (adj.homEquiv T W).symm (1 : T ⟶ E.obj W) = 1 := by
      have := homEquiv_symm_mul adj (W := W) (1 : T ⟶ E.obj W) 1
      rw [mul_one] at this
      exact left_eq_mul.1 this
    dsimp only [r]
    rw [h, hρ_one]
  have hΨ_act {T : B} (a : T ⟶ E.obj W) (f g : L.obj T ⟶ v) :
      Ψ (r a ≫ f) (r a ≫ g) = Ψ f g := by
    dsimp only [Ψ, r]
    rw [← comp_pair, p.map_comp, hρ_map, Category.id_comp]
  let e {T : B} (a : T ⟶ E.obj W) : T ⟶ p.obj U₁ := Ψ (o T) (r a⁻¹ ≫ o T)
  have he_nat {T T' : B} (k : T' ⟶ T) (a : T ⟶ E.obj W) : e (k ≫ a) = k ≫ e a := by
    dsimp only [e]
    rw [← hΨ, ho, ← Category.assoc, ← hr_nat, Category.assoc, ho, GrpObj.comp_inv]
  have hΨ_bij (T : B) : Function.Bijective fun g : L.obj T ⟶ v ↦ Ψ (o T) g := by
    refine ⟨fun f g h ↦ ?_, fun h ↦ ?_⟩
    · have h' : p.map (pair (o T) f) = p.map (pair (o T) g) := (cancel_epi (ε.inv.app T)).1 h
      obtain ⟨a, ha⟩ := hρ_eq _ _ h'
      have h₀ := congrArg (· ≫ p₀) ha
      simp only [Category.assoc, pair₀] at h₀
      have h₁ : a = 1 := (hρ_bij (o T)).1 (by simp only [← h₀, hρ_one, Category.id_comp])
      rw [h₁, hρ_one, Category.id_comp] at ha
      rw [← pair₁ (o T) f, ← ha, pair₁]
    · obtain ⟨k, hk⟩ := hlift (o T) p₀ (ε.hom.app T ≫ h)
      obtain ⟨a, ha⟩ := (hρ_bij (k ≫ p₀)).2 (o T)
      refine ⟨ρ a ≫ k ≫ p₁, ?_⟩
      have : pair (o T) (ρ a ≫ k ≫ p₁) = ρ a ≫ k :=
        pair_ext (by rw [pair₀, Category.assoc]; exact ha.symm) (by rw [pair₁, Category.assoc])
      dsimp only [Ψ]
      rw [this, p.map_comp, hρ_map, Category.id_comp, hk]
      simp
  have he_bij (T : B) : Function.Bijective (e : (T ⟶ E.obj W) → (T ⟶ p.obj U₁)) :=
    (hΨ_bij T).comp ((hr_bij (o T)).comp (Equiv.inv (T ⟶ E.obj W)).bijective)
  let Y : yoneda.obj (E.obj W) ≅ yoneda.obj (p.obj U₁) := NatIso.ofComponents
    (fun T ↦ (Equiv.ofBijective _ (he_bij T.unop)).toIso) (by
      intro T T' k
      ext a
      exact he_nat k.unop a)
  let i : p.obj U₁ ≅ E.obj W := (Yoneda.fullyFaithful.preimageIso Y).symm
  have hi {T : B} (a : T ⟶ E.obj W) : e a ≫ i.hom = a := by
    have h : a ≫ i.inv = e a := by
      have h₁ : i.inv = e (𝟙 _) := rfl
      rw [h₁, ← he_nat, Category.comp_id]
    rw [← h, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hΨi {T : B} (a b : T ⟶ E.obj W) : Ψ (r a ≫ o T) (r b ≫ o T) ≫ i.hom = b⁻¹ * a := by
    have h : r b ≫ o T = r a ≫ r (a⁻¹ * b) ≫ o T := by
      rw [← Category.assoc, ← hr_mul, mul_inv_cancel_left]
    rw [h, hΨ_act, ← hi (b⁻¹ * a)]
    dsimp only [e]
    rw [mul_inv_rev, inv_inv]
  refine ⟨⟨i, ?_⟩, fun {T} a b ↦ ?_⟩
  · let T := p.obj U₂
    obtain ⟨k, hk⟩ := hlift (o T) (d₂ ≫ p₀) (ε.hom.app T)
    have key (d : U₂ ⟶ U₁) : p.map d = Ψ (k ≫ d ≫ p₀) (k ≫ d ≫ p₁) := by
      dsimp only [Ψ]
      rw [show pair (k ≫ d ≫ p₀) (k ≫ d ≫ p₁) = k ≫ d from
        pair_ext (by rw [pair₀, Category.assoc]) (by rw [pair₁, Category.assoc]), p.map_comp, hk]
      exact (Iso.inv_hom_id_app_assoc ε T _).symm
    obtain ⟨a, ha⟩ := (hr_bij (o T)).2 (k ≫ d₂ ≫ p₀)
    obtain ⟨b, hb⟩ := (hr_bij (o T)).2 (k ≫ d₂ ≫ p₁)
    obtain ⟨c, hc⟩ := (hr_bij (o T)).2 (k ≫ d₀ ≫ p₁)
    rw [key d₀, key d₁, key d₂, h₀, h₁, ← h₂, ← ha, ← hb, ← hc, hΨi, hΨi, hΨi]
    simp [mul_assoc]
  · obtain ⟨a, rfl⟩ := (he_bij T).2 a
    obtain ⟨b, rfl⟩ := (he_bij T).2 b
    obtain ⟨c, hc₂, hc₀⟩ := hU₂ (pair (o T) (r a⁻¹ ≫ o T))
      (pair (r a⁻¹ ≫ o T) (r a⁻¹ ≫ r b⁻¹ ≫ o T)) (by rw [pair₀, pair₁])
    refine ⟨ε.inv.app T ≫ p.map c, ?_, ?_⟩
    · rw [Category.assoc, ← p.map_comp, hc₂]
    · rw [Category.assoc, ← p.map_comp, hc₀]
      exact hΨ_act _ _ _

end HigherToposTheory
