![eztoml](https://raw.githubusercontent.com/Emerging-Patterns/.github/main/assets/banners/eztoml.png)

# eztoml

TOML v1.0.0 parser, builder, and renderer for [Bend 2](https://github.com/bendlang/bend).

## Install

### Bend (without ez)

Import directly from the Bend hub (`bend` fetches it on first run):

<!-- x-release-please-start-version -->
```bend
import emerging-eztoml@0.11.0.0/main.bend as Toml
```
<!-- x-release-please-end -->

<!-- x-release-please-start-version -->
Or pin by content hash using <https://hub.bend-lang.com/name/emerging-eztoml@0.11.0.0>.
<!-- x-release-please-end -->

### With ez

Easily install with [`ez`](https://github.com/Emerging-Patterns/ez):

```bash
ez add Emerging-Patterns/eztoml
```

## Usage

<!-- x-release-please-start-version -->
```bend
import emerging-eztoml@0.11.0.0/main.bend as Toml

def main() -> IO(Unit):
  +doc = Toml.parse("[pkg]\nname = \"app\"\nver = 1\non = true\n")
  IO.print(Toml.render(doc))
```
<!-- x-release-please-end -->
